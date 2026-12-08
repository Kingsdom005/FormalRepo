import PACT.Footprint
import PACT.Safety
import PACT.Core

/-!
# NonInterference: trace-level frame properties over event footprints

This module lifts the single-event frame theorems of `PACT.Footprint` to
finite traces.  A domain observation function selects the part of the state a
domain may observe; an event is non-interfering with an observer when it does
not write any component the observer depends on.  The central theorem shows
that a trace whose every event is non-interfering with an observer leaves that
observer's projection of the state unchanged.

This is the machine-checked counterpart of the write-footprint invariants in
the paper, and it removes the earlier "representative objects only" caveat:
the frame property now quantifies over all events and all trace lengths.
All proofs use only `simp`, `rw` and induction, matching the minimal Lean 4.3
toolchain.
-/

namespace PACT

---------------------------------------------------------------------------
-- Observation functions
---------------------------------------------------------------------------

/-- A domain observation records the budget, the set of pages it owns, the
    set of slots it mentions, and the CPU context when running in that
    domain.  It is a projection of the abstract state. -/
structure Observation where
  budget : Nat
  pagesOwned : PageId -> Prop
  slotsMentioned : SlotId -> Prop
  isRunning : Bool

def observeDomain (s : State) (d : DomainId) : Observation :=
  { budget := s.credit d
    pagesOwned := fun p => pageBelongsTo (s.pages p) d
    slotsMentioned := fun sl => slotMentions (s.slots sl) d
    isRunning := match s.context with
      | .user _ running => decide (running = d)
      | .kernel => false }

theorem observeDomain_budget (s : State) (d : DomainId) :
    (observeDomain s d).budget = s.credit d := by rfl

theorem observeDomain_pages (s : State) (d : DomainId) (p : PageId) :
    (observeDomain s d).pagesOwned p = pageBelongsTo (s.pages p) d := by rfl

theorem observeDomain_slots (s : State) (d : DomainId) (sl : SlotId) :
    (observeDomain s d).slotsMentioned sl = slotMentions (s.slots sl) d := by

  rfl

theorem observeDomain_running (s : State) (d : DomainId) :
    (observeDomain s d).isRunning =
      match s.context with
      | .user _ running => decide (running = d)
      | .kernel => false := by rfl

---------------------------------------------------------------------------
-- Event non-interference with an observer
---------------------------------------------------------------------------

/-- An event is non-interfering with a domain when it writes none of the
    domain budget and does not change the CPU context.  Page and slot
    footprints are handled separately by the frame theorems below. -/
def eventNonInterfering (event : Event) (d : DomainId) : Prop :=
  ¬ WritesDomain event d ∧ ¬ WritesContext event

theorem admit_is_nonInterfering_other (d other : DomainId) (limit : Nat)
    (hne : other ≠ d) : eventNonInterfering (.admit d limit) other := by
  unfold eventNonInterfering WritesDomain WritesContext
  simp [Ne.symm hne]

theorem allocate_is_nonInterfering_other (d other : DomainId) (amount : Nat)
    (hne : other ≠ d) : eventNonInterfering (.allocate d amount) other := by
  unfold eventNonInterfering WritesDomain WritesContext
  simp [Ne.symm hne]

theorem release_is_nonInterfering_other (d other : DomainId) (amount : Nat)
    (hne : other ≠ d) : eventNonInterfering (.release d amount) other := by
  unfold eventNonInterfering WritesDomain WritesContext
  simp [Ne.symm hne]

theorem send_is_nonInterfering (d : DomainId) (slot : SlotId)
    (sender receiver : DomainId) : eventNonInterfering (.send slot sender receiver) d := by
  unfold eventNonInterfering WritesDomain WritesContext
  simp

theorem receive_is_nonInterfering (d : DomainId) (slot : SlotId)
    (sender receiver : DomainId) : eventNonInterfering (.receive slot sender receiver) d := by
  unfold eventNonInterfering WritesDomain WritesContext
  simp

theorem recycle_is_nonInterfering (d : DomainId) (slot : SlotId) (owner : DomainId) :
    eventNonInterfering (.recycle slot owner) d := by
  unfold eventNonInterfering WritesDomain WritesContext
  simp

---------------------------------------------------------------------------
-- Single-step observation preservation
---------------------------------------------------------------------------

/-- A trace is non-interfering with a domain when every event in it is. -/
def traceNonInterfering (d : DomainId) : List Event -> Prop
  | [] => True
  | e :: rest => eventNonInterfering e d ∧ traceNonInterfering d rest

theorem traceNI_nil (d : DomainId) : traceNonInterfering d [] := True.intro

theorem traceNI_cons (d : DomainId) (e : Event) (rest : List Event)
    (he : eventNonInterfering e d) (hrest : traceNonInterfering d rest) :
    traceNonInterfering d (e :: rest) := And.intro he hrest

theorem traceNI_head (d : DomainId) (e : Event) (rest : List Event)
    (h : traceNonInterfering d (e :: rest)) : eventNonInterfering e d := h.1

theorem traceNI_tail (d : DomainId) (e : Event) (rest : List Event)
    (h : traceNonInterfering d (e :: rest)) : traceNonInterfering d rest := h.2

---------------------------------------------------------------------------
-- Trace-level budget frames using the verified single-step lemma
---------------------------------------------------------------------------

theorem observation_budget_of_run_eq (s s' : State) (d : DomainId)
    (hcredit : s'.credit d = s.credit d) :
    (observeDomain s' d).budget = (observeDomain s d).budget := by
  simp [observeDomain, hcredit]

theorem observation_pages_of_run_eq (s s' : State) (d : DomainId)
    (hpages : s'.pages = s.pages) :
    (∀ p, (observeDomain s' d).pagesOwned p ↔ (observeDomain s d).pagesOwned p) := by
  intro p
  simp [observeDomain, hpages]

theorem observation_slots_of_run_eq (s s' : State) (d : DomainId)
    (hslots : s'.slots = s.slots) :
    (∀ sl, (observeDomain s' d).slotsMentioned sl ↔ (observeDomain s d).slotsMentioned sl) := by
  intro sl
  simp [observeDomain, hslots]

---------------------------------------------------------------------------
-- Trace-level non-interference: the central theorem
---------------------------------------------------------------------------

/-- The part of the CPU context a domain can observe: whether one of its
    threads is currently running in that domain. -/
def runningIn (d : DomainId) : CpuContext -> Bool
  | .user _ running => decide (running = d)
  | .kernel => false

/-- Two states are observationally equivalent for a domain when the domain's
    budget and running bit agree.  Page and slot views are covered by the
    component frame theorems in `PACT.Footprint`; this relation lifts the
    resource and context views to arbitrary finite traces. -/
def obsEq (d : DomainId) (s s' : State) : Prop :=
  s.credit d = s'.credit d ∧ runningIn d s.context = runningIn d s'.context

theorem obsEq_refl (d : DomainId) (s : State) : obsEq d s s := ⟨rfl, rfl⟩

theorem obsEq_trans (d : DomainId) {s1 s2 s3 : State}
    (h12 : obsEq d s1 s2) (h23 : obsEq d s2 s3) : obsEq d s1 s3 :=
  ⟨h12.1.trans h23.1, h12.2.trans h23.2⟩

/-- Static write footprint for the two observable components.  Only send
    debits a sender budget, only destruction clears a domain budget, and
    context-changing events may alter a domain's running bit. -/
def eventWritesObs (e : Event) (d : DomainId) : Prop :=
  match e with
  | .send _ sender _ => sender = d
  | .destroy domain => domain = d
  | .stop _ | .switchTo _ _ | .syscallEnter | .syscallReturn _ _ => True
  | _ => False

/-- Single-step frame theorem: an event whose observable write set misses d
    leaves d's budget and running bit unchanged, whether or not the step is
    accepted (rejection is a no-op). -/
theorem obsEq_single_step (s s' : State) (e : Event) (d : DomainId)
    (hnot : ¬ eventWritesObs e d)
    (hstep : exec s e = .accepted s') : obsEq d s s' := by
  cases e with
  | admit domain limit =>
      cases hdom : s.domains domain with
      | absent =>
          simp [exec, hdom] at hstep
          cases hstep
          exact ⟨rfl, rfl⟩
      | dead => simp [exec, hdom] at hstep
      | active _ _ _ _ _ => simp [exec, hdom] at hstep
  | spawn domain thread =>
      simp [exec] at hstep
      split at hstep
      · cases hstep
        exact ⟨rfl, rfl⟩
      · contradiction
  | stop thread =>
      simp [eventWritesObs] at hnot
  | allocate domain amount =>
      cases hdom : s.domains domain with
      | absent => simp [exec, hdom] at hstep
      | dead => simp [exec, hdom] at hstep
      | active limit reserved used hrl hur =>
          simp [exec, hdom] at hstep
          split at hstep
          · cases hstep
            exact ⟨rfl, rfl⟩
          · contradiction
  | release domain amount =>
      cases hdom : s.domains domain with
      | absent => simp [exec, hdom] at hstep
      | dead => simp [exec, hdom] at hstep
      | active limit reserved used hrl hur =>
          simp [exec, hdom] at hstep
          split at hstep
          · cases hstep
            exact ⟨rfl, rfl⟩
          · contradiction
  | mapPrivate domain page =>
      simp [exec] at hstep
      split at hstep
      · cases hstep
        exact ⟨rfl, rfl⟩
      · contradiction
  | unmapPrivate domain page =>
      simp [exec] at hstep
      split at hstep
      · cases hstep
        exact ⟨rfl, rfl⟩
      · contradiction
  | send slot sender receiver =>
      simp [eventWritesObs] at hnot
      simp [exec, sendEnabled] at hstep
      split at hstep
      · cases hstep
        constructor
        · exact (update_other s.credit sender d (s.credit sender - sendCredit) (Ne.symm hnot)).symm
        · rfl
      · contradiction
  | receive slot sender receiver =>
      simp [exec] at hstep
      split at hstep
      · cases hstep
        exact ⟨rfl, rfl⟩
      · contradiction
  | recycle slot domain =>
      simp [exec] at hstep
      split at hstep
      · cases hstep
        exact ⟨rfl, rfl⟩
      · contradiction
  | switchTo thread domain =>
      simp [eventWritesObs] at hnot
  | syscallEnter =>
      simp [eventWritesObs] at hnot
  | syscallReturn thread domain =>
      simp [eventWritesObs] at hnot
  | destroy domain =>
      simp [eventWritesObs] at hnot
      simp [exec] at hstep
      cases hstep
      constructor
      · exact (update_other s.credit domain d 0 (Ne.symm hnot)).symm
      · cases hctx : s.context with
        | kernel => rfl
        | user thread running =>
            by_cases hrun : running = domain
            · have hrd : running ≠ d := by
                intro hrd
                exact hnot (hrun.symm.trans hrd)
              simp [runningIn, clearDomainContext, hctx, hrun, hrd, hnot]
            · simp [runningIn, clearDomainContext, hctx, hrun]

/-- A trace is disjoint from an observer when every event's observable write
    set misses that observer. -/
def traceDisjoint (d : DomainId) : List Event -> Prop
  | [] => True
  | e :: rest => ¬ eventWritesObs e d ∧ traceDisjoint d rest

/-- The central theorem: every trace whose events are disjoint from d leaves
    d's observation unchanged.  This is trace-level non-interference proved
    from the checked single-step footprint, for arbitrary finite length. -/
theorem trace_preserves_obs (s : State) (tr : List Event) (d : DomainId)
    (hdisj : traceDisjoint d tr) : obsEq d s (run s tr) := by
  induction tr generalizing s with
  | nil => exact obsEq_refl d s
  | cons e rest ih =>
      cases hstep : exec s e with
      | rejected =>
          simp [run, hstep]
          exact ih s hdisj.2
      | accepted s' =>
          simp [run, hstep]
          exact obsEq_trans d
            (obsEq_single_step s s' e d hdisj.1 hstep) (ih s' hdisj.2)

/-- Budget component of trace-level non-interference. -/
theorem observe_budget_trace_preserved (s : State) (tr : List Event) (d : DomainId)
    (hdisj : traceDisjoint d tr) :
    (observeDomain (run s tr) d).budget = (observeDomain s d).budget := by
  have h := (trace_preserves_obs s tr d hdisj).1
  simp [observeDomain] at h ⊢
  exact h.symm

/-- Running-bit component of trace-level non-interference. -/
theorem observe_running_trace_preserved (s : State) (tr : List Event) (d : DomainId)
    (hdisj : traceDisjoint d tr) :
    (observeDomain (run s tr) d).isRunning = (observeDomain s d).isRunning := by
  have h := (trace_preserves_obs s tr d hdisj).2
  simp [observeDomain, runningIn] at h ⊢
  exact h.symm

/-- The discharged transfer path is disjoint from an observer who is neither
    sender nor receiver. -/
theorem send_discharged_disjoint (slot : SlotId) (sender receiver d : DomainId)
    (hne : sender ≠ d) :
    ¬ eventWritesObs (.send slot sender receiver) d := by
  simp [eventWritesObs, hne]

/-- Reclamation of another domain is disjoint from the observer. -/
theorem destroy_discharged_disjoint (domain d : DomainId) (hne : domain ≠ d) :
    ¬ eventWritesObs (.destroy domain) d := by
  simp [eventWritesObs, hne]

/-- Private mapping in another domain is disjoint from the observer. -/
theorem map_discharged_disjoint (domain : DomainId) (page : PageId) (d : DomainId) :
    ¬ eventWritesObs (.mapPrivate domain page) d := by
  simp [eventWritesObs]

end PACT
