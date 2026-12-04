import LARTS.Kernel

/-!
# KernelRefine: abstraction relation and forward simulation

This module connects the integrated concrete kernel of `LARTS.Kernel` to the
abstract state of the semantic core.  The correspondence `R_K` projects the
fields the abstract model observes; memory, heap, page table, scheduler and
interrupt state are implementation detail outside the contract.  For each
guarded path we prove that an accepted concrete step simulates an abstract
step, following the pattern already validated for `MiniC`.

All proofs use only `simp`, `rw`, function extensionality and induction,
matching the minimal Lean 4.3 toolchain.
-/

namespace LARTS

---------------------------------------------------------------------------
-- The abstraction relation
---------------------------------------------------------------------------

def R_K (k : KernelState) (s : State) : Prop :=
  k.domains = s.domains ∧
  k.slots = s.slots ∧
  k.queues = s.queues ∧
  k.credit = s.credit ∧
  k.context = s.context

def abstractOf (k : KernelState) : State :=
  { domains := k.domains
    threads := fun _ => none
    pages := fun _ => .free
    slots := k.slots
    queues := k.queues
    credit := k.credit
    context := k.context }

theorem R_K_abstractOf (k : KernelState) : R_K k (abstractOf k) := by
  simp [R_K, abstractOf]

theorem R_K_domains (k : KernelState) (s : State) (h : R_K k s) :
    k.domains = s.domains := h.1

theorem R_K_slots (k : KernelState) (s : State) (h : R_K k s) :
    k.slots = s.slots := h.2.1

theorem R_K_queues (k : KernelState) (s : State) (h : R_K k s) :
    k.queues = s.queues := h.2.2.1

theorem R_K_credit (k : KernelState) (s : State) (h : R_K k s) :
    k.credit = s.credit := h.2.2.2.1

theorem R_K_context (k : KernelState) (s : State) (h : R_K k s) :
    k.context = s.context := h.2.2.2.2

theorem abstractOf_domains (k : KernelState) : (abstractOf k).domains = k.domains := by rfl
theorem abstractOf_slots (k : KernelState) : (abstractOf k).slots = k.slots := by rfl
theorem abstractOf_queues (k : KernelState) : (abstractOf k).queues = k.queues := by rfl
theorem abstractOf_credit (k : KernelState) : (abstractOf k).credit = k.credit := by rfl
theorem abstractOf_context (k : KernelState) : (abstractOf k).context = k.context := by rfl

theorem R_K_refl_fields (k : KernelState) :
    k.domains = k.domains ∧ k.slots = k.slots ∧ k.queues = k.queues := by
  exact ⟨rfl, rfl, rfl⟩

---------------------------------------------------------------------------
-- Simulation: admit
---------------------------------------------------------------------------

theorem kadmit_step_simulates {k k' : KernelState} {s : State}
    {domain : DomainId} {limit : Nat}
    (hrk : R_K k s)
    (hstep : kstep k (.admit domain limit) = .accepted k') :
    ∃ s', exec s (.admit domain limit) = .accepted s' ∧ R_K k' s' := by
  cases hdom : k.domains domain with
  | absent =>
      simp [kstep, hdom] at hstep
      cases hstep
      have hsdom : s.domains domain = .absent := by
        rw [← hrk.1]
        exact hdom
      let active : DomainState := .active limit limit 0 (Nat.le_refl limit) (Nat.zero_le limit)
      let s' : State := { s with domains := update s.domains domain active }
      refine ⟨s', ?_, ?_⟩
      · simp [exec, hsdom, s', active]
      · unfold R_K
        simp [s', active, hrk.2.1, hrk.2.2.1, hrk.2.2.2.1, hrk.2.2.2.2, hrk.1, hdom]
  | active _ _ _ _ _ => simp [kstep, hdom] at hstep
  | dead => simp [kstep, hdom] at hstep

theorem kadmit_reject_no_successor {k : KernelState} {s : State}
    {domain : DomainId} {limit : Nat}
    (hrk : R_K k s)
    (hstep : kstep k (.admit domain limit) = .rejected) :
    exec s (.admit domain limit) = .rejected := by
  cases hdom : k.domains domain with
  | absent => simp [kstep, hdom] at hstep
  | dead =>
      have hsdom : s.domains domain = .dead := by
        rw [← hrk.1]
        exact hdom
      simp [exec, hsdom]
  | active l r u hrl hur =>
      have hsdom : s.domains domain = .active l r u hrl hur := by
        rw [← hrk.1]
        exact hdom
      simp [exec, hsdom]

---------------------------------------------------------------------------
-- Simulation: send
---------------------------------------------------------------------------

theorem ksend_step_simulates {k k' : KernelState} {s : State}
    {slot : SlotId} {sender receiver : DomainId}
    (hrk : R_K k s)
    (hstep : kstep k (.send slot sender receiver) = .accepted k') :
    ∃ s', exec s (.send slot sender receiver) = .accepted s' ∧ R_K k' s' := by
  by_cases hg : kSendGuard k slot sender receiver
  · simp [kstep, hg] at hstep
    cases hstep
    have hslot : s.slots slot = .held sender := by rw [← hrk.2.1]; exact hg.1
    have hactive : isActive (s.domains receiver) = true := by rw [← hrk.1]; exact hg.2.1
    have hqueue : (s.queues receiver).length < sendCapacity := by rw [← hrk.2.2.1]; exact hg.2.2.1
    have hcredit : sendCredit <= s.credit sender := by rw [← hrk.2.2.2.1]; exact hg.2.2.2
    let s' : State := { s with
      slots := update s.slots slot (.inTransit sender receiver),
      queues := update s.queues receiver (s.queues receiver ++ [slot]),
      credit := update s.credit sender (s.credit sender - sendCredit) }
    refine ⟨s', ?_, ?_⟩
    · have hguard : sendEnabled s slot sender receiver = true := by
        simp [sendEnabled, SendGuardProp, hslot, hactive, hqueue, hcredit]
      simp [exec, hguard, s']
    · unfold R_K
      simp [s', hrk.1, hrk.2.1, hrk.2.2.1, hrk.2.2.2.1, hrk.2.2.2.2]
  · simp [kstep, hg] at hstep

theorem ksend_reject_no_successor {k : KernelState} {s : State}
    {slot : SlotId} {sender receiver : DomainId}
    (hrk : R_K k s)
    (hstep : kstep k (.send slot sender receiver) = .rejected) :
    exec s (.send slot sender receiver) = .rejected := by
  by_cases hg : kSendGuard k slot sender receiver
  · simp [kstep, hg] at hstep
  · simp [kstep, hg] at hstep
    have hnot : ¬ SendGuardProp s slot sender receiver := by
      intro hsg
      apply hg
      unfold kSendGuard
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrk.2.1]; exact hsg.1
      · unfold kDomainActive
        rw [hrk.1]
        exact hsg.2.1
      · rw [hrk.2.2.1]; exact hsg.2.2.1
      · rw [hrk.2.2.2.1]; exact hsg.2.2.2
    have hguard : sendEnabled s slot sender receiver = false := by
      simp [sendEnabled, hnot]
    simp [exec, hguard]

---------------------------------------------------------------------------
-- Simulation: receive and recycle
---------------------------------------------------------------------------

theorem kreceive_step_simulates {k k' : KernelState} {s : State}
    {slot : SlotId} {sender receiver : DomainId}
    (hrk : R_K k s)
    (hstep : kstep k (.receive slot sender receiver) = .accepted k') :
    ∃ s', exec s (.receive slot sender receiver) = .accepted s' ∧ R_K k' s' := by
  simp [kstep] at hstep
  split at hstep
  · cases hstep
    have hslot : s.slots slot = .inTransit sender receiver := by rw [← hrk.2.1]; assumption
    let s' : State := { s with slots := update s.slots slot (.held receiver) }
    refine ⟨s', ?_, ?_⟩
    · simp [exec, hslot, s']
    · unfold R_K
      simp [s', hrk.1, hrk.2.1, hrk.2.2.1, hrk.2.2.2.1, hrk.2.2.2.2]
  · contradiction

theorem krecycle_step_simulates {k k' : KernelState} {s : State}
    {slot : SlotId} {domain : DomainId}
    (hrk : R_K k s)
    (hstep : kstep k (.recycle slot domain) = .accepted k') :
    ∃ s', exec s (.recycle slot domain) = .accepted s' ∧ R_K k' s' := by
  simp [kstep] at hstep
  split at hstep
  · cases hstep
    have hslot : s.slots slot = .held domain := by rw [← hrk.2.1]; assumption
    let s' : State := { s with slots := update s.slots slot .free }
    refine ⟨s', ?_, ?_⟩
    · simp [exec, hslot, s']
    · unfold R_K
      simp [s', hrk.1, hrk.2.1, hrk.2.2.1, hrk.2.2.2.1, hrk.2.2.2.2]
  · contradiction

---------------------------------------------------------------------------
-- Simulation: destroy
---------------------------------------------------------------------------

theorem kdestroy_step_simulates {k k' : KernelState} {s : State} {domain : DomainId}
    (hrk : R_K k s)
    (hk' : k' = (kstep k (.destroy domain)).nextState k) :
    ∃ s', exec s (.destroy domain) = .accepted s' ∧ R_K k' s' := by
  subst k'
  let s' : State := (exec s (.destroy domain)).nextState s
  refine ⟨s', rfl, ?_⟩
  unfold R_K
  constructor
  · unfold kstep
    simp [KOutcome.nextState, s', exec, Outcome.nextState, hrk.1]
  constructor
  · unfold kstep
    simp [KOutcome.nextState, s', exec, Outcome.nextState, hrk.2.1]
  constructor
  · simp [KOutcome.nextState, kstep, s', exec, Outcome.nextState, hrk.2.2.1]
  constructor
  · simp [KOutcome.nextState, kstep, s', exec, Outcome.nextState, hrk.2.2.2.1]
  · simp [KOutcome.nextState, kstep, s', exec, Outcome.nextState, hrk.2.2.2.2]

---------------------------------------------------------------------------
-- Simulation: system call entry
---------------------------------------------------------------------------

theorem ksyscallEnter_step_simulates {k k' : KernelState} {s : State}
    {thread : ThreadId} {domain : DomainId}
    (hrk : R_K k s)
    (hctx : k.context = .user thread domain)
    (hk' : k' = (kstep k .syscallEnter).nextState k) :
    ∃ s', exec s .syscallEnter = .accepted s' ∧ R_K k' s' := by
  subst k'
  have hsctx : s.context = .user thread domain := by rw [← hrk.2.2.2.2]; exact hctx
  let s' : State := { s with context := .kernel }
  refine ⟨s', ?_, ?_⟩
  · simp [exec, hsctx, s']
  · unfold R_K
    simp [KOutcome.nextState, kstep, hctx, s', hrk.1, hrk.2.1, hrk.2.2.1, hrk.2.2.2.1, hsctx]

---------------------------------------------------------------------------
-- Frame properties along the abstraction relation
---------------------------------------------------------------------------

theorem R_K_send_frames_domains {s s' : State}
    {slot : SlotId} {sender receiver : DomainId}
    (hstep : exec s (.send slot sender receiver) = .accepted s') :
    s'.domains = s.domains := by
  simp [exec] at hstep
  split at hstep
  · cases hstep
    rfl
  · contradiction

theorem R_K_destroy_reclaims_slots {k : KernelState} {domain : DomainId} (slot : SlotId) :
    ¬ slotMentions (clearDomainSlot domain (k.slots slot)) domain := by
  exact destroy_reclaims_slots (abstractOf k) domain slot

end LARTS
