import PACT.Safety

/-!
# MiniC: a discharged refinement slice for bounded channel transfer

This module models a minimal C subset (`MiniC`) implementing three
isolation-critical paths: bounded channel transfer (`step_send`), private
mapping at admission/load (`step_map`), and domain reclamation (`step_destroy`).
It is not a model of the whole kernel; its purpose is to discharge, for these
paths, the simulation obligation that the abstract model otherwise leaves
conditional.

The concrete state records exactly the fields the three abstract rules read or
write.  The correspondence `R_C` is a decidable field-by-field projection with
no look-ahead condition.  For each guarded path we prove that a successful
concrete step simulates an abstract step and that a rejected step has no
successor on either side; the unguarded destruction path is proved to simulate
and to reclaim every object owned by the domain.  Finite mixed MiniC traces
lift to well-formed abstract traces.
-/

namespace PACT

structure CState where
  hdr : SlotId -> SlotOwner
  queue : ChannelId -> List SlotId
  budget : DomainId -> Nat
  pages : PageId -> PageOwner
  threads : ThreadId -> Option DomainId
  domains : DomainId -> DomainState
  ctx : CpuContext

def CState.initial : CState where
  hdr := fun _ => .free
  queue := fun _ => []
  budget := fun _ => 0
  pages := fun _ => .free
  threads := fun _ => none
  domains := fun _ => .absent
  ctx := .kernel

def CGuard (c : CState) (slot : SlotId) (sender receiver : DomainId) : Prop :=
  c.hdr slot = .held sender ∧
  isActive (c.domains receiver) = true ∧
  (c.queue receiver).length < sendCapacity ∧
  sendCredit <= c.budget sender

instance cguardDecidable (c : CState) (slot : SlotId) (sender receiver : DomainId) :
    Decidable (CGuard c slot sender receiver) := by
  unfold CGuard
  infer_instance

def cstep (c : CState) (slot : SlotId) (sender receiver : DomainId) : CState × Bool :=
  if CGuard c slot sender receiver then
    ({ c with
      hdr := update c.hdr slot (.inTransit sender receiver),
      queue := update c.queue receiver (c.queue receiver ++ [slot]),
      budget := update c.budget sender (c.budget sender - sendCredit) }, true)
  else
    (c, false)

def R_C (c : CState) (s : State) : Prop :=
  c.hdr = s.slots ∧
  c.queue = s.queues ∧
  c.budget = s.credit ∧
  c.pages = s.pages ∧
  c.threads = s.threads ∧
  c.domains = s.domains ∧
  c.ctx = s.context

/-! --------------------------------------------------------------------------
   Lemma 1: successful concrete step simulates an abstract step
   -------------------------------------------------------------------------- -/

theorem csend_step_simulates {c c' : CState} {s : State}
    {slot : SlotId} {sender receiver : DomainId}
    (hrc : R_C c s)
    (hstep : cstep c slot sender receiver = (c', true)) :
    ∃ s', exec s (.send slot sender receiver) = .accepted s' ∧ R_C c' s' := by
  by_cases hg : CGuard c slot sender receiver
  · simp [cstep, hg] at hstep
    subst c'
    let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx⟩ := hrc
    have hslot : s.slots slot = .held sender := by
      rw [← hrHdr]
      exact hg.1
    have hactive : isActive (s.domains receiver) = true := by
      rw [← hrDomains]
      exact hg.2.1
    have hqueue : (s.queues receiver).length < sendCapacity := by
      rw [← hrQueue]
      exact hg.2.2.1
    have hcredit : sendCredit <= s.credit sender := by
      rw [← hrBudget]
      exact hg.2.2.2
    let s' : State := { s with
      slots := update s.slots slot (.inTransit sender receiver),
      queues := update s.queues receiver (s.queues receiver ++ [slot]),
      credit := update s.credit sender (s.credit sender - sendCredit) }
    refine ⟨s', ?_, ?_⟩
    · have hguard : sendEnabled s slot sender receiver = true := by
        simp [sendEnabled, SendGuardProp, hslot, hactive, hqueue, hcredit]
      simp [exec, hguard, s']
    · simp [R_C, s', hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx]
  · simp [cstep, hg] at hstep

/-! --------------------------------------------------------------------------
   Lemma 2: a rejected step has no successor on either side
   -------------------------------------------------------------------------- -/

theorem csend_reject_no_successor {c : CState} {s : State}
    {slot : SlotId} {sender receiver : DomainId}
    (hrc : R_C c s)
    (hstep : cstep c slot sender receiver = (c, false)) :
    exec s (.send slot sender receiver) = .rejected := by
  by_cases hg : CGuard c slot sender receiver
  · simp [cstep, hg] at hstep
  · simp [cstep, hg] at hstep
    let ⟨hrHdr, hrQueue, hrBudget, _hrPages, _hrThreads, hrDomains, _hrCtx⟩ := hrc
    have hnot : ¬ SendGuardProp s slot sender receiver := by
      intro hsg
      apply hg
      unfold CGuard
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrHdr]
        exact hsg.1
      · rw [hrDomains]
        exact hsg.2.1
      · rw [hrQueue]
        exact hsg.2.2.1
      · rw [hrBudget]
        exact hsg.2.2.2
    have hguard : sendEnabled s slot sender receiver = false := by
      simp [sendEnabled, hnot]
    simp [exec, hguard]

/-! --------------------------------------------------------------------------
   Bounded channel receipt: the companion of send, used to show that the
   refinement pattern accommodates a newly added path without any change to
   the pattern itself (extensibility evidence).
   -------------------------------------------------------------------------- -/

def CReceiveGuard (c : CState) (slot : SlotId) (sender receiver : DomainId) : Prop :=
  c.hdr slot = .inTransit sender receiver

instance creceiveGuardDecidable (c : CState) (slot : SlotId)
    (sender receiver : DomainId) :
    Decidable (CReceiveGuard c slot sender receiver) := by
  unfold CReceiveGuard
  infer_instance

def creceive (c : CState) (slot : SlotId) (sender receiver : DomainId) : CState × Bool :=
  if CReceiveGuard c slot sender receiver then
    ({ c with hdr := update c.hdr slot (.held receiver) }, true)
  else
    (c, false)

theorem creceive_step_simulates {c c' : CState} {s : State}
    {slot : SlotId} {sender receiver : DomainId}
    (hrc : R_C c s)
    (hstep : creceive c slot sender receiver = (c', true)) :
    ∃ s', exec s (.receive slot sender receiver) = .accepted s' ∧ R_C c' s' := by
  by_cases hg : CReceiveGuard c slot sender receiver
  · simp [creceive, hg] at hstep
    subst c'
    let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx⟩ := hrc
    have hslot : s.slots slot = .inTransit sender receiver := by
      rw [← hrHdr]
      exact hg
    let s' : State := { s with slots := update s.slots slot (.held receiver) }
    refine ⟨s', ?_, ?_⟩
    · simp [exec, hslot, s']
    · simp [R_C, s', hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx]
  · simp [creceive, hg] at hstep

theorem creceive_reject_no_successor {c : CState} {s : State}
    {slot : SlotId} {sender receiver : DomainId}
    (hrc : R_C c s)
    (hstep : creceive c slot sender receiver = (c, false)) :
    exec s (.receive slot sender receiver) = .rejected := by
  by_cases hg : CReceiveGuard c slot sender receiver
  · simp [creceive, hg] at hstep
  · simp [creceive, hg] at hstep
    let ⟨hrHdr, _hrQueue, _hrBudget, _hrPages, _hrThreads, _hrDomains, _hrCtx⟩ := hrc
    have hnot : s.slots slot ≠ .inTransit sender receiver := by
      intro hsr
      apply hg
      unfold CReceiveGuard
      rw [hrHdr]
      exact hsr
    simp [exec, hnot]

/-! --------------------------------------------------------------------------
   Admission/load path: private mapping of a free page
   -------------------------------------------------------------------------- -/

def CMapGuard (c : CState) (domain : DomainId) (page : PageId) : Prop :=
  isActive (c.domains domain) = true ∧ c.pages page = .free

instance cmapGuardDecidable (c : CState) (domain : DomainId) (page : PageId) :
    Decidable (CMapGuard c domain page) := by
  unfold CMapGuard
  infer_instance

def cmap (c : CState) (domain : DomainId) (page : PageId) : CState × Bool :=
  if CMapGuard c domain page then
    ({ c with pages := update c.pages page (.privatePage domain) }, true)
  else
    (c, false)

theorem cmap_step_simulates {c c' : CState} {s : State}
    {domain : DomainId} {page : PageId}
    (hrc : R_C c s)
    (hstep : cmap c domain page = (c', true)) :
    ∃ s', exec s (.mapPrivate domain page) = .accepted s' ∧ R_C c' s' := by
  by_cases hg : CMapGuard c domain page
  · simp [cmap, hg] at hstep
    subst c'
    let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx⟩ := hrc
    have hactive : isActive (s.domains domain) = true := by
      rw [← hrDomains]
      exact hg.1
    have hfree : s.pages page = .free := by
      rw [← hrPages]
      exact hg.2
    let s' : State := { s with pages := update s.pages page (.privatePage domain) }
    refine ⟨s', ?_, ?_⟩
    · simp [exec, hactive, hfree, s']
    · simp [R_C, s', hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx]
  · simp [cmap, hg] at hstep

theorem cmap_reject_no_successor {c : CState} {s : State}
    {domain : DomainId} {page : PageId}
    (hrc : R_C c s)
    (hstep : cmap c domain page = (c, false)) :
    exec s (.mapPrivate domain page) = .rejected := by
  by_cases hg : CMapGuard c domain page
  · simp [cmap, hg] at hstep
  · simp [cmap, hg] at hstep
    let ⟨_hrHdr, _hrQueue, _hrBudget, hrPages, _hrThreads, hrDomains, _hrCtx⟩ := hrc
    have hnot : ¬ (isActive (s.domains domain) = true ∧ s.pages page = .free) := by
      intro hpair
      apply hg
      constructor
      · rw [hrDomains]
        exact hpair.1
      · rw [hrPages]
        exact hpair.2
    by_cases ha : isActive (s.domains domain) = true
    · have hpf : s.pages page ≠ .free := by
        intro hfree
        exact hnot ⟨ha, hfree⟩
      simp [exec, ha, hpf]
    · simp [exec, ha]

/-! --------------------------------------------------------------------------
   Reclamation path: unconditional destruction of a domain
   -------------------------------------------------------------------------- -/

def cdestroy (c : CState) (domain : DomainId) : CState :=
  { c with
    domains := update c.domains domain .dead
    pages := fun page => clearDomainPage domain (c.pages page)
    hdr := fun slot => clearDomainSlot domain (c.hdr slot)
    queue := update c.queue domain []
    budget := update c.budget domain 0
    threads := clearDomainThread c.threads domain
    ctx := clearDomainContext c.ctx domain }

theorem cdestroy_step_simulates {c : CState} {s : State} {domain : DomainId}
    (hrc : R_C c s) :
    ∃ s', exec s (.destroy domain) = .accepted s' ∧ R_C (cdestroy c domain) s' := by
  let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx⟩ := hrc
  let s' : State := (exec s (.destroy domain)).nextState s
  refine ⟨s', rfl, ?_⟩
  unfold R_C
  constructor
  · simp [cdestroy, s', exec, Outcome.nextState, hrHdr]
  constructor
  · simp [cdestroy, s', exec, Outcome.nextState, hrQueue]
  constructor
  · simp [cdestroy, s', exec, Outcome.nextState, hrBudget]
  constructor
  · simp [cdestroy, s', exec, Outcome.nextState, hrPages]
  constructor
  · simp [cdestroy, s', exec, Outcome.nextState, hrThreads]
  constructor
  · simp [cdestroy, s', exec, Outcome.nextState, hrDomains]
  · simp [cdestroy, s', exec, Outcome.nextState, hrCtx]

theorem cdestroy_reclaims {c : CState} {s : State} {domain : DomainId}
    (hrc : R_C c s) :
    let c' := cdestroy c domain
    c'.domains domain = .dead ∧
    (∀ page, ¬ pageBelongsTo (c'.pages page) domain) ∧
    (∀ slot, ¬ slotMentions (c'.hdr slot) domain) ∧
    (∀ thread, c'.threads thread ≠ some domain) := by
  let ⟨hrHdr, _hrQueue, _hrBudget, hrPages, hrThreads, _hrDomains, _hrCtx⟩ := hrc
  dsimp [cdestroy]
  constructor
  · simp [update]
  constructor
  · intro page
    rw [hrPages]
    exact destroy_reclaims_pages s domain page
  constructor
  · intro slot
    rw [hrHdr]
    exact destroy_reclaims_slots s domain slot
  · intro thread
    rw [hrThreads]
    exact destroy_reclaims_threads s domain thread

/-! --------------------------------------------------------------------------
   Admission/load path: admit an absent domain with a fresh budget.
   The concrete state stores full `DomainState` values, so `.absent` and
   `.dead` are distinguishable and the guard cannot be weakened to a Bool.
   -------------------------------------------------------------------------- -/

def cadmit (c : CState) (domain : DomainId) (limit : Nat) : CState × Bool :=
  match c.domains domain with
  | .absent =>
      let active : DomainState :=
        .active limit limit 0 (Nat.le_refl limit) (Nat.zero_le limit)
      ({ c with domains := update c.domains domain active }, true)
  | _ => (c, false)

theorem cadmit_step_simulates {c c' : CState} {s : State}
    {domain : DomainId} {limit : Nat}
    (hrc : R_C c s)
    (hstep : cadmit c domain limit = (c', true)) :
    ∃ s', exec s (.admit domain limit) = .accepted s' ∧ R_C c' s' := by
  let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx⟩ := hrc
  cases hdom : c.domains domain with
  | absent =>
      simp [cadmit, hdom] at hstep
      cases hstep
      have hsdom : s.domains domain = .absent := by
        rw [← hrDomains]
        exact hdom
      let active : DomainState :=
        .active limit limit 0 (Nat.le_refl limit) (Nat.zero_le limit)
      let s' : State := { s with domains := update s.domains domain active }
      refine ⟨s', ?_, ?_⟩
      · simp [exec, hsdom, s', active]
      · simp [R_C, s', active, hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx]
  | active _ _ _ _ _ => simp [cadmit, hdom] at hstep
  | dead => simp [cadmit, hdom] at hstep

theorem cadmit_reject_no_successor {c : CState} {s : State}
    {domain : DomainId} {limit : Nat}
    (hrc : R_C c s)
    (hstep : cadmit c domain limit = (c, false)) :
    exec s (.admit domain limit) = .rejected := by
  let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx⟩ := hrc
  cases hdom : c.domains domain with
  | absent => simp [cadmit, hdom] at hstep
  | dead =>
      have hsdom : s.domains domain = .dead := by
        rw [← hrDomains]
        exact hdom
      simp [exec, hsdom]
  | active l r u hrl hur =>
      have hsdom : s.domains domain = .active l r u hrl hur := by
        rw [← hrDomains]
        exact hdom
      simp [exec, hsdom]

/-! --------------------------------------------------------------------------
   Scheduling/switch path: a bound, active thread may enter user context.
   The scheduler's run queue is outside the contract; the guard reads only
   the thread--domain binding and domain liveness that the abstract rule reads.
   -------------------------------------------------------------------------- -/

def CSwitchGuard (c : CState) (thread : ThreadId) (domain : DomainId) : Prop :=
  c.threads thread = some domain ∧ isActive (c.domains domain) = true

instance cswitchGuardDecidable (c : CState) (thread : ThreadId) (domain : DomainId) :
    Decidable (CSwitchGuard c thread domain) := by
  unfold CSwitchGuard
  infer_instance

def cswitch (c : CState) (thread : ThreadId) (domain : DomainId) : CState × Bool :=
  if CSwitchGuard c thread domain then
    ({ c with ctx := .user thread domain }, true)
  else (c, false)

theorem cswitch_step_simulates {c c' : CState} {s : State}
    {thread : ThreadId} {domain : DomainId}
    (hrc : R_C c s)
    (hstep : cswitch c thread domain = (c', true)) :
    ∃ s', exec s (.switchTo thread domain) = .accepted s' ∧ R_C c' s' := by
  by_cases hg : CSwitchGuard c thread domain
  · simp [cswitch, hg] at hstep
    cases hstep
    let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx⟩ := hrc
    have hthread : s.threads thread = some domain := by
      rw [← hrThreads]
      exact hg.1
    have hactive : isActive (s.domains domain) = true := by
      rw [← hrDomains]
      exact hg.2
    let s' : State := { s with context := .user thread domain }
    refine ⟨s', ?_, ?_⟩
    · simp [exec, hthread, hactive, s']
    · unfold R_C
      simp [s', hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains]
  · simp [cswitch, hg] at hstep

theorem cswitch_reject_no_successor {c : CState} {s : State}
    {thread : ThreadId} {domain : DomainId}
    (hrc : R_C c s)
    (hstep : cswitch c thread domain = (c, false)) :
    exec s (.switchTo thread domain) = .rejected := by
  by_cases hg : CSwitchGuard c thread domain
  · simp [cswitch, hg] at hstep
  · simp [cswitch, hg] at hstep
    let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx⟩ := hrc
    have hnot : ¬ (s.threads thread = some domain ∧
        isActive (s.domains domain) = true) := by
      intro hp
      apply hg
      constructor
      · rw [hrThreads]
        exact hp.1
      · rw [hrDomains]
        exact hp.2
    by_cases ht : s.threads thread = some domain
    · have hna : isActive (s.domains domain) = false := by
        cases hi : isActive (s.domains domain)
        · rfl
        · exact False.elim (hnot ⟨ht, hi⟩)
      simp [exec, ht, hna]
    · simp [exec, ht]

/-! --------------------------------------------------------------------------
   Syscall-entry path: user context enters kernel context; a kernel context
   cannot enter again, on either side of the correspondence.
   -------------------------------------------------------------------------- -/

def csyscallEnter (c : CState) : CState × Bool :=
  match c.ctx with
  | .user _ _ => ({ c with ctx := .kernel }, true)
  | .kernel => (c, false)

theorem csyscallEnter_step_simulates {c c' : CState} {s : State}
    (hrc : R_C c s)
    (hstep : csyscallEnter c = (c', true)) :
    ∃ s', exec s .syscallEnter = .accepted s' ∧ R_C c' s' := by
  let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx⟩ := hrc
  cases hctx : c.ctx with
  | kernel => simp [csyscallEnter, hctx] at hstep
  | user t d =>
      simp [csyscallEnter, hctx] at hstep
      cases hstep
      have hsctx : s.context = .user t d := by
        rw [← hrCtx]
        exact hctx
      let s' : State := { s with context := .kernel }
      refine ⟨s', ?_, ?_⟩
      · simp [exec, hsctx, s']
      · unfold R_C
        simp [s', hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains]

theorem csyscallEnter_reject_no_successor {c : CState} {s : State}
    (hrc : R_C c s)
    (hstep : csyscallEnter c = (c, false)) :
    exec s .syscallEnter = .rejected := by
  let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx⟩ := hrc
  cases hctx : c.ctx with
  | user _ _ => simp [csyscallEnter, hctx] at hstep
  | kernel =>
      have hsctx : s.context = .kernel := by
        rw [← hrCtx]
        exact hctx
      simp [exec, hsctx]

/-! --------------------------------------------------------------------------
   Lemma 3: finite MiniC traces lift to abstract traces
   -------------------------------------------------------------------------- -/

def CStep (c : CState) (slot : SlotId) (sender receiver : DomainId) : CState :=
  (cstep c slot sender receiver).1

def AStep (s : State) (slot : SlotId) (sender receiver : DomainId) : State :=
  (exec s (.send slot sender receiver)).nextState s

abbrev Trace := List (SlotId × DomainId × DomainId)

def runC (c : CState) : Trace -> CState
  | [] => c
  | (slot, sender, receiver) :: rest => runC (CStep c slot sender receiver) rest

def runA (s : State) : Trace -> State
  | [] => s
  | (slot, sender, receiver) :: rest => runA (AStep s slot sender receiver) rest

theorem csend_trace_lifts {c : CState} {s : State}
    (hrc : R_C c s) (hwf : WellFormed s) (tr : Trace) :
    R_C (runC c tr) (runA s tr) ∧ WellFormed (runA s tr) := by
  induction tr generalizing c s with
  | nil => exact ⟨hrc, hwf⟩
  | cons head rest ih =>
      let ⟨slot, sender, receiver⟩ := head
      by_cases hg : CGuard c slot sender receiver
      · have hstepC : cstep c slot sender receiver = (CStep c slot sender receiver, true) := by
          simp [cstep, CStep, hg]
        let ⟨s', hstepA, hrc'⟩ := csend_step_simulates hrc hstepC
        have hwf' : WellFormed s' := accepted_preserves_wellFormed hwf hstepA
        have hAS : AStep s slot sender receiver = s' := by
          simp [AStep, hstepA, Outcome.nextState]
        have hres := ih hrc' hwf'
        rw [← hAS] at hres
        exact hres
      · have hstepC : cstep c slot sender receiver = (c, false) := by
          simp [cstep, hg]
        have hstepA : exec s (.send slot sender receiver) = .rejected :=
          csend_reject_no_successor hrc hstepC
        have hCS : CStep c slot sender receiver = c := by
          simp [CStep, hstepC]
        have hAS : AStep s slot sender receiver = s := by
          simp [AStep, hstepA, Outcome.nextState]
        have hres := ih hrc hwf
        rw [← hCS, ← hAS] at hres
        exact hres

/-! --------------------------------------------------------------------------
   Mixed traces over all three discharged paths
   -------------------------------------------------------------------------- -/

inductive CAction where
  | send (slot : SlotId) (sender receiver : DomainId)
  | map (domain : DomainId) (page : PageId)
  | destroy (domain : DomainId)
  | admit (domain : DomainId) (limit : Nat)
  | switch (thread : ThreadId) (domain : DomainId)
  | syscallEnter

def stepC (c : CState) (a : CAction) : CState × Bool :=
  match a with
  | .send slot sender receiver => cstep c slot sender receiver
  | .map domain page => cmap c domain page
  | .destroy domain => (cdestroy c domain, true)
  | .admit domain limit => cadmit c domain limit
  | .switch thread domain => cswitch c thread domain
  | .syscallEnter => csyscallEnter c

def stepA (s : State) (a : CAction) : Outcome :=
  match a with
  | .send slot sender receiver => exec s (.send slot sender receiver)
  | .map domain page => exec s (.mapPrivate domain page)
  | .destroy domain => exec s (.destroy domain)
  | .admit domain limit => exec s (.admit domain limit)
  | .switch thread domain => exec s (.switchTo thread domain)
  | .syscallEnter => exec s .syscallEnter

def CMapStep (c : CState) (domain : DomainId) (page : PageId) : CState :=
  (cmap c domain page).1

abbrev CTrace := List CAction

def runCT (c : CState) : CTrace -> CState
  | [] => c
  | a :: rest => runCT (stepC c a).1 rest

def runAT (s : State) : CTrace -> State
  | [] => s
  | a :: rest => runAT (Outcome.nextState s (stepA s a)) rest

theorem mixed_trace_lifts {c : CState} {s : State}
    (hrc : R_C c s) (hwf : WellFormed s) (tr : CTrace) :
    R_C (runCT c tr) (runAT s tr) ∧ WellFormed (runAT s tr) := by
  induction tr generalizing c s with
  | nil => exact ⟨hrc, hwf⟩
  | cons a rest ih =>
      cases a with
      | send slot sender receiver =>
          by_cases hg : CGuard c slot sender receiver
          · have hstepC : cstep c slot sender receiver =
                (CStep c slot sender receiver, true) := by
              simp [cstep, CStep, hg]
            let ⟨s', hstepA, hrc'⟩ := csend_step_simulates hrc hstepC
            have hwf' : WellFormed s' := accepted_preserves_wellFormed hwf hstepA
            have hstepCs : stepC c (CAction.send slot sender receiver) =
                (CStep c slot sender receiver, true) := by
              simp [stepC, hstepC]
            have hstepAs : stepA s (CAction.send slot sender receiver) =
                .accepted s' := by
              simp [stepA, hstepA]
            have hAS : (stepA s (CAction.send slot sender receiver)).nextState s = s' := by
              simp [hstepAs, Outcome.nextState]
            simp [runCT, runAT, hstepCs, hAS]
            exact ih hrc' hwf'
          · have hstepC : cstep c slot sender receiver = (c, false) := by
              simp [cstep, hg]
            have hstepA : exec s (.send slot sender receiver) = .rejected :=
              csend_reject_no_successor hrc hstepC
            have hstepCs : stepC c (CAction.send slot sender receiver) = (c, false) := by
              simp [stepC, hstepC]
            have hstepAs : stepA s (CAction.send slot sender receiver) = .rejected := by
              simp [stepA, hstepA]
            have hAS : (stepA s (CAction.send slot sender receiver)).nextState s = s := by
              simp [hstepAs, Outcome.nextState]
            simp [runCT, runAT, hstepCs, hAS]
            exact ih hrc hwf
      | map domain page =>
          by_cases hg : CMapGuard c domain page
          · have hstepC : cmap c domain page =
                (CMapStep c domain page, true) := by
              simp [cmap, CMapStep, hg]
            let ⟨s', hstepA, hrc'⟩ := cmap_step_simulates hrc hstepC
            have hwf' : WellFormed s' := accepted_preserves_wellFormed hwf hstepA
            have hstepCs : stepC c (CAction.map domain page) =
                (CMapStep c domain page, true) := by
              simp [stepC, hstepC]
            have hstepAs : stepA s (CAction.map domain page) = .accepted s' := by
              simp [stepA, hstepA]
            have hAS : (stepA s (CAction.map domain page)).nextState s = s' := by
              simp [hstepAs, Outcome.nextState]
            simp [runCT, runAT, hstepCs, hAS]
            exact ih hrc' hwf'
          · have hstepC : cmap c domain page = (c, false) := by
              simp [cmap, hg]
            have hstepA : exec s (.mapPrivate domain page) = .rejected :=
              cmap_reject_no_successor hrc hstepC
            have hstepCs : stepC c (CAction.map domain page) = (c, false) := by
              simp [stepC, hstepC]
            have hstepAs : stepA s (CAction.map domain page) = .rejected := by
              simp [stepA, hstepA]
            have hAS : (stepA s (CAction.map domain page)).nextState s = s := by
              simp [hstepAs, Outcome.nextState]
            simp [runCT, runAT, hstepCs, hAS]
            exact ih hrc hwf
      | destroy domain =>
          let ⟨s', hstepA, hrc'⟩ := cdestroy_step_simulates (domain := domain) hrc
          have hwf' : WellFormed s' := accepted_preserves_wellFormed hwf hstepA
          have hstepCs : stepC c (CAction.destroy domain) =
              (cdestroy c domain, true) := by
            simp [stepC]
          have hstepAs : stepA s (CAction.destroy domain) = .accepted s' := by
            simp [stepA, hstepA]
          have hAS : (stepA s (CAction.destroy domain)).nextState s = s' := by
            simp [hstepAs, Outcome.nextState]
          simp [runCT, runAT, hstepCs, hAS]
          exact ih hrc' hwf'
      | admit domain limit =>
          cases hdom : c.domains domain with
          | absent =>
              let c' := (cadmit c domain limit).1
              have hstepC : cadmit c domain limit = (c', true) := by
                simp [cadmit, hdom]
              let ⟨s', hstepA, hrc'⟩ := cadmit_step_simulates hrc hstepC
              have hwf' : WellFormed s' := accepted_preserves_wellFormed hwf hstepA
              have hstepCs : stepC c (CAction.admit domain limit) = (c', true) := by
                rw [stepC]
                exact hstepC
              have hstepAs : stepA s (CAction.admit domain limit) = .accepted s' := by
                simp [stepA, hstepA]
              have hAS : (stepA s (CAction.admit domain limit)).nextState s = s' := by
                simp [hstepAs, Outcome.nextState]
              simp [runCT, runAT, hstepCs, hAS]
              exact ih hrc' hwf'
          | active _ _ _ _ _ =>
              have hstepC : cadmit c domain limit = (c, false) := by
                simp [cadmit, hdom]
              have hstepA : exec s (.admit domain limit) = .rejected :=
                cadmit_reject_no_successor hrc hstepC
              have hstepCs : stepC c (CAction.admit domain limit) = (c, false) := by
                simp [stepC, hstepC]
              have hstepAs : stepA s (CAction.admit domain limit) = .rejected := by
                simp [stepA, hstepA]
              have hAS : (stepA s (CAction.admit domain limit)).nextState s = s := by
                simp [hstepAs, Outcome.nextState]
              simp [runCT, runAT, hstepCs, hAS]
              exact ih hrc hwf
          | dead =>
              have hstepC : cadmit c domain limit = (c, false) := by
                simp [cadmit, hdom]
              have hstepA : exec s (.admit domain limit) = .rejected :=
                cadmit_reject_no_successor hrc hstepC
              have hstepCs : stepC c (CAction.admit domain limit) = (c, false) := by
                simp [stepC, hstepC]
              have hstepAs : stepA s (CAction.admit domain limit) = .rejected := by
                simp [stepA, hstepA]
              have hAS : (stepA s (CAction.admit domain limit)).nextState s = s := by
                simp [hstepAs, Outcome.nextState]
              simp [runCT, runAT, hstepCs, hAS]
              exact ih hrc hwf
      | switch thread domain =>
          by_cases hg : CSwitchGuard c thread domain
          · let c' := (cswitch c thread domain).1
            have hstepC : cswitch c thread domain = (c', true) := by
              simp [cswitch, hg]
            let ⟨s', hstepA, hrc'⟩ := cswitch_step_simulates hrc hstepC
            have hwf' : WellFormed s' := accepted_preserves_wellFormed hwf hstepA
            have hstepCs : stepC c (CAction.switch thread domain) = (c', true) := by
              rw [stepC]
              exact hstepC
            have hstepAs : stepA s (CAction.switch thread domain) = .accepted s' := by
              simp [stepA, hstepA]
            have hAS : (stepA s (CAction.switch thread domain)).nextState s = s' := by
              simp [hstepAs, Outcome.nextState]
            simp [runCT, runAT, hstepCs, hAS]
            exact ih hrc' hwf'
          · have hstepC : cswitch c thread domain = (c, false) := by
              simp [cswitch, hg]
            have hstepA : exec s (.switchTo thread domain) = .rejected :=
              cswitch_reject_no_successor hrc hstepC
            have hstepCs : stepC c (CAction.switch thread domain) = (c, false) := by
              simp [stepC, hstepC]
            have hstepAs : stepA s (CAction.switch thread domain) = .rejected := by
              simp [stepA, hstepA]
            have hAS : (stepA s (CAction.switch thread domain)).nextState s = s := by
              simp [hstepAs, Outcome.nextState]
            simp [runCT, runAT, hstepCs, hAS]
            exact ih hrc hwf
      | syscallEnter =>
          cases hctx : c.ctx with
          | user t d =>
              let c' := (csyscallEnter c).1
              have hstepC : csyscallEnter c = (c', true) := by
                simp [csyscallEnter, hctx]
              let ⟨s', hstepA, hrc'⟩ := csyscallEnter_step_simulates hrc hstepC
              have hwf' : WellFormed s' := accepted_preserves_wellFormed hwf hstepA
              have hstepCs : stepC c CAction.syscallEnter = (c', true) := by
                rw [stepC]
                exact hstepC
              have hstepAs : stepA s CAction.syscallEnter = .accepted s' := by
                simp [stepA, hstepA]
              have hAS : (stepA s CAction.syscallEnter).nextState s = s' := by
                simp [hstepAs, Outcome.nextState]
              simp [runCT, runAT, hstepCs, hAS]
              exact ih hrc' hwf'
          | kernel =>
              have hstepC : csyscallEnter c = (c, false) := by
                simp [csyscallEnter, hctx]
              have hstepA : exec s .syscallEnter = .rejected :=
                csyscallEnter_reject_no_successor hrc hstepC
              have hstepCs : stepC c CAction.syscallEnter = (c, false) := by
                simp [stepC, hstepC]
              have hstepAs : stepA s CAction.syscallEnter = .rejected := by
                simp [stepA, hstepA]
              have hAS : (stepA s CAction.syscallEnter).nextState s = s := by
                simp [hstepAs, Outcome.nextState]
              simp [runCT, runAT, hstepCs, hAS]
              exact ih hrc hwf

/-! --------------------------------------------------------------------------
   Executable trace replay (evidence for selected-trace consistency)
   -------------------------------------------------------------------------- -/

/-! Flag sequence produced by replaying a trace on the concrete machine. -/
def replayFlags (c : CState) : Trace -> List Bool
  | [] => []
  | (slot, sender, receiver) :: rest =>
      (cstep c slot sender receiver).2 ::
        replayFlags (CStep c slot sender receiver) rest

/-! A matched initial pair with several sender-held slots for one receiver, so
   that a multi-step trace can exercise success, capacity rejection and the
   no-double-send case. -/
def mkScenario (sender receiver : DomainId) (slots : List SlotId) (cr cap : Nat) :
    CState × State :=
  let active : DomainState := .active cap cap 0 (Nat.le_refl cap) (Nat.zero_le cap)
  let held : SlotId -> SlotOwner :=
    fun x => if slots.contains x then .held sender else .free
  let s : State := { State.initial with
    domains := fun x => if x = sender || x = receiver then active else .absent,
    slots := held,
    credit := fun x => if x = sender then cr else 0 }
  let c : CState := { CState.initial with
    hdr := held,
    domains := fun x => if x = sender || x = receiver then active else .absent,
    budget := fun x => if x = sender then cr else 0 }
  (c, s)

/-! Trace 1: four successful sends filling the queue, then a fifth that is
   rejected because the channel is full.  Trace 2 repeats a send of an
   already-transferred slot, which is rejected on ownership grounds. -/
#eval let (c, _s) := mkScenario 1 2 [10, 11, 12, 13, 14] 8 4
      replayFlags c [(10,1,2), (11,1,2), (12,1,2), (13,1,2), (14,1,2)]

#eval let (c, _s) := mkScenario 1 2 [10] 8 4
      replayFlags c [(10,1,2), (10,1,2)]

#eval let (c, _s) := mkScenario 1 2 [10, 11] 1 4
      replayFlags c [(10,1,2), (11,1,2)]

/-! Mixed replay over all three paths: a private mapping, a duplicate mapping
   (rejected because the page is no longer free), and domain reclamation. -/
def replayMixedFlags (c : CState) : CTrace -> List Bool
  | [] => []
  | a :: rest => (stepC c a).2 :: replayMixedFlags (stepC c a).1 rest

#eval let active : DomainState := .active 4 4 0 (Nat.le_refl 4) (Nat.zero_le 4)
      let c : CState := { CState.initial with
        domains := fun d => if d = 1 then active else .absent }
      replayMixedFlags c [CAction.map 1 7, CAction.map 1 7, CAction.destroy 1]

/-! Mixed replay from an active sender: a successful send followed by
   destruction of the sender domain. -/
#eval let (c, _s) := mkScenario 1 2 [10] 8 4
      replayMixedFlags c [CAction.send 10 1 2, CAction.destroy 1]

/-! --------------------------------------------------------------------------
   Remaining event classes: lifecycle and resource paths.

   The first six slices were chosen from the isolation-critical concerns;
   these seven are the remaining constructors of the executable transition
   function.  They are discharged with exactly the same schema: a concrete
   guard/step pair, an accepting-step simulation and a rejected-step lemma.
   -------------------------------------------------------------------------- -/

def CSpawnGuard (c : CState) (domain : DomainId) (thread : ThreadId) : Prop :=
  isActive (c.domains domain) = true ∧ c.threads thread = none

instance cspawnGuardDecidable (c : CState) (domain : DomainId) (thread : ThreadId) :
    Decidable (CSpawnGuard c domain thread) := by
  unfold CSpawnGuard
  infer_instance

def cspawn (c : CState) (domain : DomainId) (thread : ThreadId) : CState × Bool :=
  if CSpawnGuard c domain thread then
    ({ c with threads := update c.threads thread (some domain) }, true)
  else (c, false)

theorem cspawn_step_simulates {c c' : CState} {s : State}
    {domain : DomainId} {thread : ThreadId}
    (hrc : R_C c s) (hstep : cspawn c domain thread = (c', true)) :
    ∃ s', exec s (.spawn domain thread) = .accepted s' ∧ R_C c' s' := by
  by_cases hg : CSpawnGuard c domain thread
  · simp [cspawn, hg] at hstep
    subst c'
    let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx⟩ := hrc
    have hactive : isActive (s.domains domain) = true := by
      rw [← hrDomains]
      exact hg.1
    have hthread : s.threads thread = none := by
      rw [← hrThreads]
      exact hg.2
    let s' : State := { s with threads := update s.threads thread (some domain) }
    refine ⟨s', ?_, ?_⟩
    · simp [exec, hactive, hthread, s']
    · simp [R_C, s', hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx]
  · simp [cspawn, hg] at hstep

theorem cspawn_reject_no_successor {c : CState} {s : State}
    {domain : DomainId} {thread : ThreadId}
    (hrc : R_C c s) (hstep : cspawn c domain thread = (c, false)) :
    exec s (.spawn domain thread) = .rejected := by
  by_cases hg : CSpawnGuard c domain thread
  · simp [cspawn, hg] at hstep
  · simp [cspawn, hg] at hstep
    let ⟨_hrHdr, _hrQueue, _hrBudget, _hrPages, hrThreads, hrDomains, _hrCtx⟩ := hrc
    have hnot : ¬ (isActive (s.domains domain) = true ∧ s.threads thread = none) := by
      intro hp
      apply hg
      constructor
      · rw [hrDomains]
        exact hp.1
      · rw [hrThreads]
        exact hp.2
    by_cases ha : isActive (s.domains domain) = true
    · have ht : s.threads thread ≠ none := by
        intro h
        exact hnot ⟨ha, h⟩
      simp [exec, ha, ht]
    · simp [exec, ha]

/-! Stop unbinds a thread and drops a running user context. -/

def cstop (c : CState) (thread : ThreadId) : CState × Bool :=
  match c.threads thread with
  | none => (c, false)
  | some _ =>
      let ctx : CpuContext :=
        match c.ctx with
        | .user running _ => if running = thread then .kernel else c.ctx
        | .kernel => .kernel
      ({ c with threads := update c.threads thread none, ctx := ctx }, true)

theorem cstop_step_simulates {c c' : CState} {s : State} {thread : ThreadId}
    (hrc : R_C c s) (hstep : cstop c thread = (c', true)) :
    ∃ s', exec s (.stop thread) = .accepted s' ∧ R_C c' s' := by
  let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx⟩ := hrc
  cases hth : c.threads thread with
  | none => simp [cstop, hth] at hstep
  | some d =>
      simp [cstop, hth] at hstep
      cases hstep
      have hsTh : s.threads thread = some d := by
        rw [← hrThreads]
        exact hth
      let ctx : CpuContext :=
        match c.ctx with
        | .user running _ => if running = thread then .kernel else c.ctx
        | .kernel => .kernel
      let s' : State := { s with threads := update s.threads thread none, context := ctx }
      refine ⟨s', ?_, ?_⟩
      · simp [exec, hsTh, s', ctx, hrCtx]
        rfl
      · simp [R_C, s', ctx, hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains]

theorem cstop_reject_no_successor {c : CState} {s : State} {thread : ThreadId}
    (hrc : R_C c s) (hstep : cstop c thread = (c, false)) :
    exec s (.stop thread) = .rejected := by
  let ⟨_hrHdr, _hrQueue, _hrBudget, _hrPages, hrThreads, _hrDomains, _hrCtx⟩ := hrc
  cases hth : c.threads thread with
  | some _ => simp [cstop, hth] at hstep
  | none =>
      have hsTh : s.threads thread = none := by
        rw [← hrThreads]
        exact hth
      simp [exec, hsTh]

/-! Allocation and release read the proof-carrying budget. -/

def CAllocGuard (c : CState) (domain : DomainId) (amount : Nat) : Prop :=
  match c.domains domain with
  | .active _ reserved used _ _ => used + amount <= reserved
  | _ => False

instance callocGuardDecidable (c : CState) (domain : DomainId) (amount : Nat) :
    Decidable (CAllocGuard c domain amount) := by
  unfold CAllocGuard
  cases h : c.domains domain with
  | active _ _ used _ _ => simp [h]; infer_instance
  | absent => simp [h]; infer_instance
  | dead => simp [h]; infer_instance

def callocate (c : CState) (domain : DomainId) (amount : Nat) : CState × Bool :=
  match c.domains domain with
  | .active limit reserved used hrl hur =>
      if hcap : used + amount <= reserved then
        let active : DomainState := .active limit reserved (used + amount) hrl hcap
        ({ c with domains := update c.domains domain active }, true)
      else (c, false)
  | _ => (c, false)

theorem callocate_step_simulates {c c' : CState} {s : State}
    {domain : DomainId} {amount : Nat}
    (hrc : R_C c s) (hstep : callocate c domain amount = (c', true)) :
    ∃ s', exec s (.allocate domain amount) = .accepted s' ∧ R_C c' s' := by
  let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx⟩ := hrc
  cases hdom : c.domains domain with
  | active limit reserved used hrl hur =>
      by_cases hcap : used + amount <= reserved
      · simp [callocate, hdom, hcap] at hstep
        cases hstep
        have hsdom : s.domains domain = .active limit reserved used hrl hur := by
          rw [← hrDomains]
          exact hdom
        let active : DomainState := .active limit reserved (used + amount) hrl hcap
        let s' : State := { s with domains := update s.domains domain active }
        refine ⟨s', ?_, ?_⟩
        · simp [exec, hsdom, hcap, s', active]
        · simp [R_C, s', active, hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx]
      · simp [callocate, hdom, hcap] at hstep
  | absent => simp [callocate, hdom] at hstep
  | dead => simp [callocate, hdom] at hstep

theorem callocate_reject_no_successor {c : CState} {s : State}
    {domain : DomainId} {amount : Nat}
    (hrc : R_C c s) (hstep : callocate c domain amount = (c, false)) :
    exec s (.allocate domain amount) = .rejected := by
  let ⟨_hrHdr, _hrQueue, _hrBudget, _hrPages, _hrThreads, hrDomains, _hrCtx⟩ := hrc
  cases hdom : c.domains domain with
  | active limit reserved used hrl hur =>
      by_cases hcap : used + amount <= reserved
      · simp [callocate, hdom, hcap] at hstep
      · have hsdom : s.domains domain = .active limit reserved used hrl hur := by
          rw [← hrDomains]
          exact hdom
        simp [exec, hsdom, hcap]
  | absent =>
      have hsdom : s.domains domain = .absent := by
        rw [← hrDomains]
        exact hdom
      simp [exec, hsdom]
  | dead =>
      have hsdom : s.domains domain = .dead := by
        rw [← hrDomains]
        exact hdom
      simp [exec, hsdom]

def CReleaseGuard (c : CState) (domain : DomainId) (amount : Nat) : Prop :=
  match c.domains domain with
  | .active _ _ used _ _ => amount <= used
  | _ => False

instance creleaseGuardDecidable (c : CState) (domain : DomainId) (amount : Nat) :
    Decidable (CReleaseGuard c domain amount) := by
  unfold CReleaseGuard
  cases h : c.domains domain with
  | active _ _ used _ _ => simp [h]; infer_instance
  | absent => simp [h]; infer_instance
  | dead => simp [h]; infer_instance

def crelease (c : CState) (domain : DomainId) (amount : Nat) : CState × Bool :=
  match c.domains domain with
  | .active limit reserved used hrl hur =>
      if hcap : amount <= used then
        let active : DomainState := .active limit reserved (used - amount) hrl
          (Nat.le_trans (Nat.sub_le used amount) hur)
        ({ c with domains := update c.domains domain active }, true)
      else (c, false)
  | _ => (c, false)

theorem crelease_step_simulates {c c' : CState} {s : State}
    {domain : DomainId} {amount : Nat}
    (hrc : R_C c s) (hstep : crelease c domain amount = (c', true)) :
    ∃ s', exec s (.release domain amount) = .accepted s' ∧ R_C c' s' := by
  let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx⟩ := hrc
  cases hdom : c.domains domain with
  | active limit reserved used hrl hur =>
      by_cases hcap : amount <= used
      · simp [crelease, hdom, hcap] at hstep
        cases hstep
        have hsdom : s.domains domain = .active limit reserved used hrl hur := by
          rw [← hrDomains]
          exact hdom
        let active : DomainState := .active limit reserved (used - amount) hrl
          (Nat.le_trans (Nat.sub_le used amount) hur)
        let s' : State := { s with domains := update s.domains domain active }
        refine ⟨s', ?_, ?_⟩
        · simp [exec, hsdom, hcap, s', active]
        · simp [R_C, s', active, hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx]
      · simp [crelease, hdom, hcap] at hstep
  | absent => simp [crelease, hdom] at hstep
  | dead => simp [crelease, hdom] at hstep

theorem crelease_reject_no_successor {c : CState} {s : State}
    {domain : DomainId} {amount : Nat}
    (hrc : R_C c s) (hstep : crelease c domain amount = (c, false)) :
    exec s (.release domain amount) = .rejected := by
  let ⟨_hrHdr, _hrQueue, _hrBudget, _hrPages, _hrThreads, hrDomains, _hrCtx⟩ := hrc
  cases hdom : c.domains domain with
  | active limit reserved used hrl hur =>
      by_cases hcap : amount <= used
      · simp [crelease, hdom, hcap] at hstep
      · have hsdom : s.domains domain = .active limit reserved used hrl hur := by
          rw [← hrDomains]
          exact hdom
        simp [exec, hsdom, hcap]
  | absent =>
      have hsdom : s.domains domain = .absent := by
        rw [← hrDomains]
        exact hdom
      simp [exec, hsdom]
  | dead =>
      have hsdom : s.domains domain = .dead := by
        rw [← hrDomains]
        exact hdom
      simp [exec, hsdom]

/-! Unmapping and recycling are owner-gated single-field updates. -/

def CUnmapGuard (c : CState) (domain : DomainId) (page : PageId) : Prop :=
  c.pages page = .privatePage domain

instance cunmapGuardDecidable (c : CState) (domain : DomainId) (page : PageId) :
    Decidable (CUnmapGuard c domain page) := by
  unfold CUnmapGuard
  infer_instance

def cunmap (c : CState) (domain : DomainId) (page : PageId) : CState × Bool :=
  if CUnmapGuard c domain page then
    ({ c with pages := update c.pages page .free }, true)
  else (c, false)

theorem cunmap_step_simulates {c c' : CState} {s : State}
    {domain : DomainId} {page : PageId}
    (hrc : R_C c s) (hstep : cunmap c domain page = (c', true)) :
    ∃ s', exec s (.unmapPrivate domain page) = .accepted s' ∧ R_C c' s' := by
  by_cases hg : CUnmapGuard c domain page
  · simp [cunmap, hg] at hstep
    subst c'
    let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx⟩ := hrc
    have hpg : s.pages page = .privatePage domain := by
      rw [← hrPages]
      exact hg
    let s' : State := { s with pages := update s.pages page .free }
    refine ⟨s', ?_, ?_⟩
    · simp [exec, hpg, s']
    · simp [R_C, s', hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx]
  · simp [cunmap, hg] at hstep

theorem cunmap_reject_no_successor {c : CState} {s : State}
    {domain : DomainId} {page : PageId}
    (hrc : R_C c s) (hstep : cunmap c domain page = (c, false)) :
    exec s (.unmapPrivate domain page) = .rejected := by
  by_cases hg : CUnmapGuard c domain page
  · simp [cunmap, hg] at hstep
  · simp [cunmap, hg] at hstep
    let ⟨_hrHdr, _hrQueue, _hrBudget, hrPages, _hrThreads, _hrDomains, _hrCtx⟩ := hrc
    have hnot : s.pages page ≠ .privatePage domain := by
      intro hp
      apply hg
      unfold CUnmapGuard
      rw [hrPages]
      exact hp
    simp [exec, hnot]

def CRecycleGuard (c : CState) (domain : DomainId) (slot : SlotId) : Prop :=
  c.hdr slot = .held domain

instance crecycleGuardDecidable (c : CState) (domain : DomainId) (slot : SlotId) :
    Decidable (CRecycleGuard c domain slot) := by
  unfold CRecycleGuard
  infer_instance

def crecycle (c : CState) (domain : DomainId) (slot : SlotId) : CState × Bool :=
  if CRecycleGuard c domain slot then
    ({ c with hdr := update c.hdr slot .free }, true)
  else (c, false)

theorem crecycle_step_simulates {c c' : CState} {s : State}
    {domain : DomainId} {slot : SlotId}
    (hrc : R_C c s) (hstep : crecycle c domain slot = (c', true)) :
    ∃ s', exec s (.recycle slot domain) = .accepted s' ∧ R_C c' s' := by
  by_cases hg : CRecycleGuard c domain slot
  · simp [crecycle, hg] at hstep
    subst c'
    let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx⟩ := hrc
    have hsl : s.slots slot = .held domain := by
      rw [← hrHdr]
      exact hg
    let s' : State := { s with slots := update s.slots slot .free }
    refine ⟨s', ?_, ?_⟩
    · simp [exec, hsl, s']
    · simp [R_C, s', hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx]
  · simp [crecycle, hg] at hstep

theorem crecycle_reject_no_successor {c : CState} {s : State}
    {domain : DomainId} {slot : SlotId}
    (hrc : R_C c s) (hstep : crecycle c domain slot = (c, false)) :
    exec s (.recycle slot domain) = .rejected := by
  by_cases hg : CRecycleGuard c domain slot
  · simp [crecycle, hg] at hstep
  · simp [crecycle, hg] at hstep
    let ⟨hrHdr, _hrQueue, _hrBudget, _hrPages, _hrThreads, _hrDomains, _hrCtx⟩ := hrc
    have hnot : s.slots slot ≠ .held domain := by
      intro hsl
      apply hg
      unfold CRecycleGuard
      rw [hrHdr]
      exact hsl
    simp [exec, hnot]

/-! Syscall return restores a bound, active thread's user context. -/

def CReturnGuard (c : CState) (thread : ThreadId) (domain : DomainId) : Prop :=
  c.threads thread = some domain ∧ isActive (c.domains domain) = true

instance creturnGuardDecidable (c : CState) (thread : ThreadId) (domain : DomainId) :
    Decidable (CReturnGuard c thread domain) := by
  unfold CReturnGuard
  infer_instance

def csyscallReturn (c : CState) (thread : ThreadId) (domain : DomainId) : CState × Bool :=
  if CReturnGuard c thread domain then
    ({ c with ctx := .user thread domain }, true)
  else (c, false)

theorem csyscallReturn_step_simulates {c c' : CState} {s : State}
    {thread : ThreadId} {domain : DomainId}
    (hrc : R_C c s) (hstep : csyscallReturn c thread domain = (c', true)) :
    ∃ s', exec s (.syscallReturn thread domain) = .accepted s' ∧ R_C c' s' := by
  by_cases hg : CReturnGuard c thread domain
  · simp [csyscallReturn, hg] at hstep
    subst c'
    let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains, hrCtx⟩ := hrc
    have hthread : s.threads thread = some domain := by
      rw [← hrThreads]
      exact hg.1
    have hactive : isActive (s.domains domain) = true := by
      rw [← hrDomains]
      exact hg.2
    let s' : State := { s with context := .user thread domain }
    refine ⟨s', ?_, ?_⟩
    · simp [exec, hthread, hactive, s']
    · unfold R_C
      simp [s', hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrDomains]
  · simp [csyscallReturn, hg] at hstep

theorem csyscallReturn_reject_no_successor {c : CState} {s : State}
    {thread : ThreadId} {domain : DomainId}
    (hrc : R_C c s) (hstep : csyscallReturn c thread domain = (c, false)) :
    exec s (.syscallReturn thread domain) = .rejected := by
  by_cases hg : CReturnGuard c thread domain
  · simp [csyscallReturn, hg] at hstep
  · simp [csyscallReturn, hg] at hstep
    let ⟨_hrHdr, _hrQueue, _hrBudget, _hrPages, hrThreads, hrDomains, _hrCtx⟩ := hrc
    have hnot : ¬ (s.threads thread = some domain ∧
        isActive (s.domains domain) = true) := by
      intro hp
      apply hg
      constructor
      · rw [hrThreads]
        exact hp.1
      · rw [hrDomains]
        exact hp.2
    by_cases ht : s.threads thread = some domain
    · have hna : isActive (s.domains domain) = false := by
        cases hi : isActive (s.domains domain)
        · rfl
        · exact False.elim (hnot ⟨ht, hi⟩)
      simp [exec, ht, hna]
    · simp [exec, ht]

end PACT
