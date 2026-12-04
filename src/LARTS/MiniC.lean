import LARTS.Safety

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

namespace LARTS

structure CState where
  hdr : SlotId -> SlotOwner
  queue : ChannelId -> List SlotId
  budget : DomainId -> Nat
  pages : PageId -> PageOwner
  threads : ThreadId -> Option DomainId
  active : DomainId -> Bool
  ctx : CpuContext

def CState.initial : CState where
  hdr := fun _ => .free
  queue := fun _ => []
  budget := fun _ => 0
  pages := fun _ => .free
  threads := fun _ => none
  active := fun _ => false
  ctx := .kernel

def CGuard (c : CState) (slot : SlotId) (sender receiver : DomainId) : Prop :=
  c.hdr slot = .held sender ∧
  c.active receiver = true ∧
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
  (∀ d, c.active d = isActive (s.domains d)) ∧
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
    let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrActive, hrCtx⟩ := hrc
    have hslot : s.slots slot = .held sender := by
      rw [← hrHdr]
      exact hg.1
    have hactive : isActive (s.domains receiver) = true := by
      rw [← hrActive receiver]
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
    · rw [hrHdr, hrQueue, hrBudget]
      simp [R_C, s', hrPages, hrThreads, hrActive, hrCtx]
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
    let ⟨hrHdr, hrQueue, hrBudget, _hrPages, _hrThreads, hrActive, _hrCtx⟩ := hrc
    have hnot : ¬ SendGuardProp s slot sender receiver := by
      intro hsg
      apply hg
      unfold CGuard
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrHdr]
        exact hsg.1
      · rw [hrActive receiver]
        exact hsg.2.1
      · rw [hrQueue]
        exact hsg.2.2.1
      · rw [hrBudget]
        exact hsg.2.2.2
    have hguard : sendEnabled s slot sender receiver = false := by
      simp [sendEnabled, hnot]
    simp [exec, hguard]

/-! --------------------------------------------------------------------------
   Admission/load path: private mapping of a free page
   -------------------------------------------------------------------------- -/

def CMapGuard (c : CState) (domain : DomainId) (page : PageId) : Prop :=
  c.active domain = true ∧ c.pages page = .free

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
    let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrActive, hrCtx⟩ := hrc
    have hactive : isActive (s.domains domain) = true := by
      rw [← hrActive domain]
      exact hg.1
    have hfree : s.pages page = .free := by
      rw [← hrPages]
      exact hg.2
    let s' : State := { s with pages := update s.pages page (.privatePage domain) }
    refine ⟨s', ?_, ?_⟩
    · simp [exec, hactive, hfree, s']
    · rw [hrHdr, hrQueue, hrBudget]
      simp [R_C, s', hrPages, hrThreads, hrActive, hrCtx]
  · simp [cmap, hg] at hstep

theorem cmap_reject_no_successor {c : CState} {s : State}
    {domain : DomainId} {page : PageId}
    (hrc : R_C c s)
    (hstep : cmap c domain page = (c, false)) :
    exec s (.mapPrivate domain page) = .rejected := by
  by_cases hg : CMapGuard c domain page
  · simp [cmap, hg] at hstep
  · simp [cmap, hg] at hstep
    let ⟨_hrHdr, _hrQueue, _hrBudget, hrPages, _hrThreads, hrActive, _hrCtx⟩ := hrc
    have hnot : ¬ (isActive (s.domains domain) = true ∧ s.pages page = .free) := by
      intro hpair
      apply hg
      constructor
      · rw [hrActive domain]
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
    active := update c.active domain false
    pages := fun page => clearDomainPage domain (c.pages page)
    hdr := fun slot => clearDomainSlot domain (c.hdr slot)
    queue := update c.queue domain []
    budget := update c.budget domain 0
    threads := clearDomainThread c.threads domain
    ctx := clearDomainContext c.ctx domain }

theorem cdestroy_step_simulates {c : CState} {s : State} {domain : DomainId}
    (hrc : R_C c s) :
    ∃ s', exec s (.destroy domain) = .accepted s' ∧ R_C (cdestroy c domain) s' := by
  let ⟨hrHdr, hrQueue, hrBudget, hrPages, hrThreads, hrActive, hrCtx⟩ := hrc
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
  · intro d
    by_cases hd : d = domain
    · subst d
      simp [cdestroy, s', exec, Outcome.nextState, update, isActive]
    · simp [cdestroy, s', exec, Outcome.nextState, update, hd, hrActive d]
  · simp [cdestroy, s', exec, Outcome.nextState, hrCtx]

theorem cdestroy_reclaims {c : CState} {s : State} {domain : DomainId}
    (hrc : R_C c s) :
    let c' := cdestroy c domain
    c'.active domain = false ∧
    (∀ page, ¬ pageBelongsTo (c'.pages page) domain) ∧
    (∀ slot, ¬ slotMentions (c'.hdr slot) domain) ∧
    (∀ thread, c'.threads thread ≠ some domain) := by
  let ⟨hrHdr, _hrQueue, _hrBudget, hrPages, hrThreads, _hrActive, _hrCtx⟩ := hrc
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

def stepC (c : CState) (a : CAction) : CState × Bool :=
  match a with
  | .send slot sender receiver => cstep c slot sender receiver
  | .map domain page => cmap c domain page
  | .destroy domain => (cdestroy c domain, true)

def stepA (s : State) (a : CAction) : Outcome :=
  match a with
  | .send slot sender receiver => exec s (.send slot sender receiver)
  | .map domain page => exec s (.mapPrivate domain page)
  | .destroy domain => exec s (.destroy domain)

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

/-! --------------------------------------------------------------------------
   Executable trace replay (evidence for selected-trace consistency)
   -------------------------------------------------------------------------- -/

def mkPair (d sender receiver : DomainId) (l : SlotId) (cr : Nat) : CState × State :=
  let active : DomainState := .active 8 8 0 (Nat.le_refl 8) (Nat.zero_le 8)
  let s : State := { State.initial with
    domains := fun x => if x = d || x = sender || x = receiver then active else .absent,
    slots := fun x => if x = l then .held sender else .free,
    credit := fun x => if x = sender then cr else 0 }
  let c : CState := { CState.initial with
    hdr := fun x => if x = l then .held sender else .free,
    active := fun x => if x = d || x = sender || x = receiver then true else false,
    budget := fun x => if x = sender then cr else 0 }
  (c, s)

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
    active := fun x => x = sender || x = receiver,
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

#eval let c : CState := { CState.initial with active := fun d => d = 1 }
      replayMixedFlags c [CAction.map 1 7, CAction.map 1 7, CAction.destroy 1]

/-! Mixed replay from an active sender: a successful send followed by
   destruction of the sender domain. -/
#eval let (c, _s) := mkScenario 1 2 [10] 8 4
      replayMixedFlags c [CAction.send 10 1 2, CAction.destroy 1]

end LARTS
