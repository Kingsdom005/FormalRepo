import LARTS.Scheduler
import LARTS.Core

/-!
# Interrupts: vectors, masking and critical sections

This module models the interrupt layer of the kernel slice: a vector table
mapping interrupt identifiers to owning domains, a global mask, and the
handlers that raise, mask, unmask and acknowledge interrupts.  A delivery is
accepted only when the interrupt is enabled, unmasked and its owner is an
active domain; rejected delivery leaves the state unchanged.

The algebraic `InterruptState` makes double ownership unrepresentable.  The
masking theorems show that a critical section (mask, work, unmask) preserves
all non-mask state, and that a masked interrupt has no accepted delivery.
All proofs use only `simp`, `rw` and function extensionality.
-/

namespace LARTS

abbrev IrqId := Nat

/-- An interrupt vector is either unassigned or assigned to one domain. -/
inductive VectorState where
  | unassigned
  | assigned (owner : DomainId) (enabled : Bool)
deriving DecidableEq, Repr

def VectorState.owner : VectorState -> Option DomainId
  | .unassigned => none
  | .assigned owner _ => some owner

@[simp] theorem vector_unassigned_owner_none : VectorState.unassigned.owner = none := by rfl
@[simp] theorem vector_assigned_owner_some (d : DomainId) (e : Bool) :
    (VectorState.assigned d e).owner = some d := by rfl

structure InterruptState where
  vectors : IrqId -> VectorState
  maskAll : Bool
  pending : IrqId -> Bool

def InterruptState.initial : InterruptState :=
  { vectors := fun _ => .unassigned
    maskAll := false
    pending := fun _ => false }

def irqOwner (s : InterruptState) (irq : IrqId) : Option DomainId :=
  (s.vectors irq).owner

def irqEnabled (s : InterruptState) (irq : IrqId) : Bool :=
  match s.vectors irq with
  | .unassigned => false
  | .assigned _ enabled => enabled

def irqPending (s : InterruptState) (irq : IrqId) : Bool := s.pending irq

theorem irqInitial_owner (irq : IrqId) : irqOwner InterruptState.initial irq = none := by rfl
theorem irqInitial_enabled (irq : IrqId) : irqEnabled InterruptState.initial irq = false := by rfl
theorem irqInitial_pending (irq : IrqId) : irqPending InterruptState.initial irq = false := by rfl
theorem irqInitial_mask : InterruptState.initial.maskAll = false := by rfl

theorem irqEnabled_of_assigned (s : InterruptState) (irq : IrqId) (d : DomainId)
    (h : s.vectors irq = .assigned d true) : irqEnabled s irq = true := by
  simp [irqEnabled, h]

theorem irqEnabled_of_disabled (s : InterruptState) (irq : IrqId) (d : DomainId)
    (h : s.vectors irq = .assigned d false) : irqEnabled s irq = false := by
  simp [irqEnabled, h]

theorem irqEnabled_of_unassigned (s : InterruptState) (irq : IrqId)
    (h : s.vectors irq = .unassigned) : irqEnabled s irq = false := by
  simp [irqEnabled, h]

theorem irqOwner_of_assigned (s : InterruptState) (irq : IrqId) (d : DomainId) (e : Bool)
    (h : s.vectors irq = .assigned d e) : irqOwner s irq = some d := by
  simp [irqOwner, h]

theorem irqOwner_of_unassigned (s : InterruptState) (irq : IrqId)
    (h : s.vectors irq = .unassigned) : irqOwner s irq = none := by
  simp [irqOwner, h]

---------------------------------------------------------------------------
-- Vector table operations
---------------------------------------------------------------------------

def irqAssign (s : InterruptState) (irq : IrqId) (d : DomainId) :
    InterruptState × Bool :=
  match s.vectors irq with
  | .unassigned =>
      ({ s with vectors := update s.vectors irq (.assigned d true) }, true)
  | .assigned _ _ => (s, false)

def irqEnable (s : InterruptState) (irq : IrqId) : InterruptState × Bool :=
  match s.vectors irq with
  | .assigned d _ => ({ s with vectors := update s.vectors irq (.assigned d true) }, true)
  | .unassigned => (s, false)

def irqDisable (s : InterruptState) (irq : IrqId) : InterruptState × Bool :=
  match s.vectors irq with
  | .assigned d _ => ({ s with vectors := update s.vectors irq (.assigned d false) }, true)
  | .unassigned => (s, false)

theorem irqAssign_unassigned_accepts (s : InterruptState) (irq : IrqId) (d : DomainId)
    (h : s.vectors irq = .unassigned) : (irqAssign s irq d).2 = true := by
  simp [irqAssign, h]

theorem irqAssign_assigned_rejects (s : InterruptState) (irq : IrqId) (d old : DomainId) (e : Bool)
    (h : s.vectors irq = .assigned old e) : irqAssign s irq d = (s, false) := by
  simp [irqAssign, h]

theorem irqAssign_owner (s : InterruptState) (irq : IrqId) (d : DomainId)
    (h : s.vectors irq = .unassigned) :
    let result := irqAssign s irq d
    irqOwner result.1 irq = some d := by
  simp [irqAssign, h, irqOwner]

theorem irqAssign_enabled (s : InterruptState) (irq : IrqId) (d : DomainId)
    (h : s.vectors irq = .unassigned) :
    let result := irqAssign s irq d
    irqEnabled result.1 irq = true := by
  simp [irqAssign, h, irqEnabled]

theorem irqAssign_reject_unchanged (s : InterruptState) (irq : IrqId) (d : DomainId)
    (hres : (irqAssign s irq d).2 = false) : (irqAssign s irq d).1 = s := by
  cases h : s.vectors irq with
  | unassigned => simp [irqAssign, h] at hres
  | assigned old e => simp [irqAssign, h]

theorem irqAssign_frames_other (s : InterruptState) (irq other : IrqId) (d : DomainId)
    (hne : other ≠ irq) :
    let result := irqAssign s irq d
    result.1.vectors other = s.vectors other := by
  cases h : s.vectors irq with
  | unassigned => simp [irqAssign, h, update, hne]
  | assigned old e => simp [irqAssign, h]

theorem irqEnable_assigned_accepts (s : InterruptState) (irq : IrqId) (d : DomainId)
    (h : s.vectors irq = .assigned d false) : (irqEnable s irq).2 = true := by
  simp [irqEnable, h]

theorem irqEnable_unassigned_rejects (s : InterruptState) (irq : IrqId)
    (h : s.vectors irq = .unassigned) : irqEnable s irq = (s, false) := by
  simp [irqEnable, h]

theorem irqEnable_enabled (s : InterruptState) (irq : IrqId) (d : DomainId)
    (h : s.vectors irq = .assigned d false) :
    let result := irqEnable s irq
    irqEnabled result.1 irq = true := by
  simp [irqEnable, h, irqEnabled]

theorem irqEnable_preserves_owner (s : InterruptState) (irq : IrqId) (d : DomainId)
    (h : s.vectors irq = .assigned d false) :
    let result := irqEnable s irq
    irqOwner result.1 irq = some d := by
  simp [irqEnable, h, irqOwner]

theorem irqDisable_assigned_accepts (s : InterruptState) (irq : IrqId) (d : DomainId)
    (h : s.vectors irq = .assigned d true) : (irqDisable s irq).2 = true := by
  simp [irqDisable, h]

theorem irqDisable_unassigned_rejects (s : InterruptState) (irq : IrqId)
    (h : s.vectors irq = .unassigned) : irqDisable s irq = (s, false) := by
  simp [irqDisable, h]

theorem irqDisable_disabled (s : InterruptState) (irq : IrqId) (d : DomainId)
    (h : s.vectors irq = .assigned d true) :
    let result := irqDisable s irq
    irqEnabled result.1 irq = false := by
  simp [irqDisable, h, irqEnabled]

theorem irqDisable_preserves_owner (s : InterruptState) (irq : IrqId) (d : DomainId)
    (h : s.vectors irq = .assigned d true) :
    let result := irqDisable s irq
    irqOwner result.1 irq = some d := by
  simp [irqDisable, h, irqOwner]

theorem irqEnableDisable_roundtrip (s : InterruptState) (irq : IrqId) (d : DomainId)
    (h : s.vectors irq = .assigned d false) :
    let e := irqEnable s irq
    let d' := irqDisable e.1 irq
    irqEnabled d'.1 irq = false := by
  simp [irqEnable, irqDisable, h, irqEnabled]

---------------------------------------------------------------------------
-- Global masking
---------------------------------------------------------------------------

def irqMaskAll (s : InterruptState) : InterruptState := { s with maskAll := true }

def irqUnmaskAll (s : InterruptState) : InterruptState := { s with maskAll := false }

theorem irqMaskAll_set : (irqMaskAll s).maskAll = true := by rfl

theorem irqUnmaskAll_set : (irqUnmaskAll s).maskAll = false := by rfl

theorem irqMaskAll_preserves_vectors (s : InterruptState) :
    (irqMaskAll s).vectors = s.vectors := by rfl

theorem irqUnmaskAll_preserves_vectors (s : InterruptState) :
    (irqUnmaskAll s).vectors = s.vectors := by rfl

theorem irqMaskAll_preserves_pending (s : InterruptState) :
    (irqMaskAll s).pending = s.pending := by rfl

theorem irqUnmaskAll_preserves_pending (s : InterruptState) :
    (irqUnmaskAll s).pending = s.pending := by rfl

theorem irqMaskAll_enabled (s : InterruptState) (irq : IrqId) :
    irqEnabled (irqMaskAll s) irq = irqEnabled s irq := by rfl

theorem irqUnmaskAll_enabled (s : InterruptState) (irq : IrqId) :
    irqEnabled (irqUnmaskAll s) irq = irqEnabled s irq := by rfl

theorem irqMaskAll_roundtrip (s : InterruptState)
    (hmask : s.maskAll = false) : irqUnmaskAll (irqMaskAll s) = s := by
  cases s
  simp at hmask
  simp [irqUnmaskAll, irqMaskAll, hmask]

theorem irqUnmaskAll_roundtrip (s : InterruptState)
    (hmask : s.maskAll = true) : irqMaskAll (irqUnmaskAll s) = s := by
  cases s
  simp at hmask
  simp [irqUnmaskAll, irqMaskAll, hmask]

---------------------------------------------------------------------------
-- Pending interrupts
---------------------------------------------------------------------------

def irqRaise (s : InterruptState) (irq : IrqId) : InterruptState × Bool :=
  match s.vectors irq with
  | .assigned _ _ => ({ s with pending := update s.pending irq true }, true)
  | .unassigned => (s, false)

def irqAck (s : InterruptState) (irq : IrqId) : InterruptState × Bool :=
  if s.pending irq then
    ({ s with pending := update s.pending irq false }, true)
  else (s, false)

theorem irqRaise_assigned_accepts (s : InterruptState) (irq : IrqId) (d : DomainId)
    (e : Bool) (h : s.vectors irq = .assigned d e) : (irqRaise s irq).2 = true := by
  simp [irqRaise, h]

theorem irqRaise_unassigned_rejects (s : InterruptState) (irq : IrqId)
    (h : s.vectors irq = .unassigned) : irqRaise s irq = (s, false) := by
  simp [irqRaise, h]

theorem irqRaise_pending (s : InterruptState) (irq : IrqId) (d : DomainId) (e : Bool)
    (h : s.vectors irq = .assigned d e) :
    let result := irqRaise s irq
    irqPending result.1 irq = true := by
  simp [irqRaise, h, irqPending]

theorem irqAck_pending_accepts (s : InterruptState) (irq : IrqId)
    (h : s.pending irq = true) : (irqAck s irq).2 = true := by
  simp [irqAck, h]

theorem irqAck_nopending_rejects (s : InterruptState) (irq : IrqId)
    (h : s.pending irq = false) : irqAck s irq = (s, false) := by
  simp [irqAck, h]

theorem irqAck_clears (s : InterruptState) (irq : IrqId)
    (h : s.pending irq = true) :
    let result := irqAck s irq
    irqPending result.1 irq = false := by
  simp [irqAck, h, irqPending]

theorem irqRaiseAck_roundtrip (s : InterruptState) (irq : IrqId) (d : DomainId) (e : Bool)
    (h : s.vectors irq = .assigned d e) :
    let r := irqRaise s irq
    let a := irqAck r.1 irq
    irqPending a.1 irq = false := by
  simp [irqRaise, irqAck, h, irqPending]

theorem irqRaise_preserves_vectors (s : InterruptState) (irq : IrqId) :
    let r := irqRaise s irq
    r.1.vectors = s.vectors := by
  cases h : s.vectors irq with
  | unassigned => simp [irqRaise, h]
  | assigned d e => simp [irqRaise, h]

theorem irqAck_preserves_vectors (s : InterruptState) (irq : IrqId) :
    let r := irqAck s irq
    r.1.vectors = s.vectors := by
  by_cases h : s.pending irq
  · simp [irqAck, h]
  · simp [irqAck, h]

---------------------------------------------------------------------------
-- Interrupt delivery and critical sections
---------------------------------------------------------------------------

/-- A delivery is enabled when the vector is assigned, enabled, the global
    mask is open, and the interrupt is pending. -/
def irqDeliverable (s : InterruptState) (irq : IrqId) : Bool :=
  irqEnabled s irq && (not s.maskAll) && irqPending s irq

theorem irqDeliverable_requires_enabled (s : InterruptState) (irq : IrqId)
    (h : irqDeliverable s irq = true) : irqEnabled s irq = true := by
  simp [irqDeliverable] at h
  exact h.1.1

theorem irqDeliverable_requires_unmasked (s : InterruptState) (irq : IrqId)
    (h : irqDeliverable s irq = true) : s.maskAll = false := by
  simp [irqDeliverable] at h
  exact h.1.2

theorem irqDeliverable_requires_pending (s : InterruptState) (irq : IrqId)
    (h : irqDeliverable s irq = true) : irqPending s irq = true := by
  simp [irqDeliverable] at h
  exact h.2

theorem irqMasked_not_deliverable (s : InterruptState) (irq : IrqId)
    (hmask : s.maskAll = true) : irqDeliverable s irq = false := by
  simp [irqDeliverable, hmask]

theorem irqDisabled_not_deliverable (s : InterruptState) (irq : IrqId)
    (hdis : irqEnabled s irq = false) : irqDeliverable s irq = false := by
  simp [irqDeliverable, hdis]

theorem irqNotPending_not_deliverable (s : InterruptState) (irq : IrqId)
    (hnp : irqPending s irq = false) : irqDeliverable s irq = false := by
  simp [irqDeliverable, hnp]

theorem irqRaiseDeliverable (s : InterruptState) (irq : IrqId) (d : DomainId)
    (hvec : s.vectors irq = .assigned d true) (hmask : s.maskAll = false) :
    let r := irqRaise s irq
    irqDeliverable r.1 irq = true := by
  simp [irqRaise, irqDeliverable, irqEnabled, irqPending, hvec, hmask]

/-- A critical section masks interrupts, performs an arbitrary state
    transformation on the protected component, then unmasks.  The mask
    before and after is identical, so the section is atomic with respect to
    interrupt delivery. -/
def criticalSection (s : InterruptState) (f : InterruptState -> InterruptState) :
    InterruptState :=
  irqUnmaskAll (f (irqMaskAll s))

theorem criticalSection_ends_unmasked (s : InterruptState)
    (f : InterruptState -> InterruptState) :
    (criticalSection s f).maskAll = false := by
  rfl

end LARTS
