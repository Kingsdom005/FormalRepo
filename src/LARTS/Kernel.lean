import LARTS.Interrupts
import LARTS.Heap
import LARTS.MiniC
import LARTS.Core

/-!
# Kernel: an integrated concrete kernel state and step function

This module integrates the subsystem models developed so far into one
concrete kernel state: a machine memory, a heap allocator, a page table, a
register file, a scheduler and an interrupt controller.  It defines one
executable `kstep` covering the protection-relevant paths of the abstract
model, with explicit rejection for guard violations.

The point of this integration is not to verify a production kernel.  It is to
show that the abstract `State` used in the semantic core can be realised by one
coherent concrete machine whose individual subsystems have already been proved
independently.  Module `KernelRefine` connects `kstep` back to the abstract
`exec` by a forward simulation.

All proofs use only `simp`, `rw`, function extensionality and case analysis,
matching the minimal Lean 4.3 toolchain.
-/

namespace LARTS

---------------------------------------------------------------------------
-- Integrated kernel state
---------------------------------------------------------------------------

/-- The concrete kernel state aggregates all subsystem states.  It is kept as
    a flat structure (rather than nested) so that the correspondence to the
    abstract `State` is a field-by-field projection. -/
structure KernelState where
  mem : Memory
  heap : Heap
  pt : PageTable
  regs : Regs
  sched : Scheduler
  irqs : InterruptState
  domains : DomainId -> DomainState
  slots : SlotId -> SlotOwner
  queues : ChannelId -> List SlotId
  credit : DomainId -> Nat
  context : CpuContext

def KernelState.initial (regionCount : Nat) (blockCount : Nat) : KernelState :=
  { mem := Memory.initial (fun _ => false)
    heap := Heap.initial blockCount
    pt := PageTable.initial
    regs := Regs.initial
    sched := Scheduler.initial
    irqs := InterruptState.initial
    domains := fun _ => .absent
    slots := fun _ => .free
    queues := fun _ => []
    credit := fun _ => 0
    context := .kernel }

---------------------------------------------------------------------------
-- Kernel actions
---------------------------------------------------------------------------

inductive KAction where
  | admit (domain : DomainId) (limit : Nat)
  | spawn (domain : DomainId) (thread : ThreadId) (slice : Nat)
  | allocate (domain : DomainId) (size : Nat)
  | release (domain : DomainId) (amount : Nat)
  | mapPrivate (domain : DomainId) (page : PageId)
  | unmapPrivate (domain : DomainId) (page : PageId)
  | send (slot : SlotId) (sender receiver : DomainId)
  | receive (slot : SlotId) (sender receiver : DomainId)
  | recycle (slot : SlotId) (domain : DomainId)
  | switchTo (thread : ThreadId) (domain : DomainId)
  | syscallEnter
  | syscallReturn (thread : ThreadId) (domain : DomainId)
  | irqAssign (irq : IrqId) (domain : DomainId)
  | irqRaise (irq : IrqId)
  | irqAck (irq : IrqId)
  | destroy (domain : DomainId)

inductive KOutcome where
  | accepted (state : KernelState)
  | rejected

def KOutcome.nextState (prior : KernelState) : KOutcome -> KernelState
  | .accepted state => state
  | .rejected => prior

def KOutcome.acceptedFlag : KOutcome -> Bool
  | .accepted _ => true
  | .rejected => false

---------------------------------------------------------------------------
-- Guard helpers
---------------------------------------------------------------------------

def kDomainActive (k : KernelState) (d : DomainId) : Bool := isActive (k.domains d)

def kMapGuard (k : KernelState) (d : DomainId) (p : PageId) : Prop :=
  kDomainActive k d = true ∧ k.pt p = .absent

instance kMapGuardDecidable (k : KernelState) (d : DomainId) (p : PageId) :
    Decidable (kMapGuard k d p) := by
  unfold kMapGuard
  infer_instance

def kAllocGuard (k : KernelState) (d : DomainId) (amount : Nat) : Bool :=
  match k.domains d with
  | .active limit reserved used hrl hur => decide (used + amount <= reserved)
  | _ => false

def kSendGuard (k : KernelState) (slot : SlotId) (sender receiver : DomainId) : Prop :=
  k.slots slot = .held sender ∧ kDomainActive k receiver = true ∧
    (k.queues receiver).length < sendCapacity ∧ sendCredit <= k.credit sender

instance kSendGuardDecidable (k : KernelState) (slot : SlotId) (sender receiver : DomainId) :
    Decidable (kSendGuard k slot sender receiver) := by
  unfold kSendGuard
  infer_instance

---------------------------------------------------------------------------
-- The kernel step function
---------------------------------------------------------------------------

def kstep (k : KernelState) : KAction -> KOutcome
  | .admit domain limit =>
      match k.domains domain with
      | .absent =>
          let active : DomainState :=
            .active limit limit 0 (Nat.le_refl limit) (Nat.zero_le limit)
          .accepted { k with domains := update k.domains domain active }
      | _ => .rejected
  | .spawn domain thread slice =>
      if kDomainActive k domain = true then
        match schedEnqueue k.sched thread slice with
        | (sched', true) => .accepted { k with
            sched := sched'
            slots := update k.slots thread (.held domain) }
        | _ => .rejected
      else .rejected
  | .allocate domain amount =>
      if kAllocGuard k domain amount then
        match k.heap.freeList with
        | [] => .rejected
        | _ =>
            let hres := heapAlloc k.heap domain amount
            .accepted { k with heap := hres.1 }
      else .rejected
  | .release domain amount =>
      match k.domains domain with
      | .active limit reserved used hrl hur =>
          if amount <= used then
            let active : DomainState := .active limit reserved (used - amount) hrl
              (Nat.le_trans (Nat.sub_le used amount) hur)
            .accepted { k with domains := update k.domains domain active }
          else .rejected
      | _ => .rejected
  | .mapPrivate domain page =>
      if hguard : kMapGuard k domain page then
        .accepted { k with pt := ptMap k.pt page .userReadWrite domain }
      else .rejected
  | .unmapPrivate domain page =>
      if k.pt page = .present .userReadWrite domain then
        .accepted { k with pt := ptUnmap k.pt page }
      else .rejected
  | .send slot sender receiver =>
      if kSendGuard k slot sender receiver then
        .accepted { k with
          slots := update k.slots slot (.inTransit sender receiver),
          queues := update k.queues receiver (k.queues receiver ++ [slot]),
          credit := update k.credit sender (k.credit sender - sendCredit) }
      else .rejected
  | .receive slot sender receiver =>
      if k.slots slot = .inTransit sender receiver then
        .accepted { k with slots := update k.slots slot (.held receiver) }
      else .rejected
  | .recycle slot domain =>
      if k.slots slot = .held domain then
        .accepted { k with slots := update k.slots slot .free }
      else .rejected
  | .switchTo thread domain =>
      if k.sched.states thread = .running && kDomainActive k domain = true then
        .accepted { k with context := .user thread domain }
      else .rejected
  | .syscallEnter =>
      match k.context with
      | .user _ _ => .accepted { k with context := .kernel }
      | .kernel => .rejected
  | .syscallReturn thread domain =>
      if kDomainActive k domain = true then
        .accepted { k with context := .user thread domain }
      else .rejected
  | .irqAssign irq domain =>
      match irqAssign k.irqs irq domain with
      | (irqs', true) => .accepted { k with irqs := irqs' }
      | _ => .rejected
  | .irqRaise irq =>
      match irqRaise k.irqs irq with
      | (irqs', true) => .accepted { k with irqs := irqs' }
      | _ => .rejected
  | .irqAck irq =>
      match irqAck k.irqs irq with
      | (irqs', true) => .accepted { k with irqs := irqs' }
      | _ => .rejected
  | .destroy domain =>
      .accepted { k with
        domains := update k.domains domain .dead
        slots := fun slot => clearDomainSlot domain (k.slots slot)
        queues := update k.queues domain []
        credit := update k.credit domain 0
        context := clearDomainContext k.context domain }

end LARTS
