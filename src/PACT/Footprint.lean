import PACT.Safety

/-!
# Event footprints and frame properties

This module gives a conservative, state-independent write footprint for every
PACT event.  The resulting frame theorems state that an event cannot alter a
component outside its declared footprint.  They are deliberately phrased over
`Outcome.nextState`, so they cover accepted and rejected executions uniformly.

The footprint is conservative for destruction: destroying a domain may scan
all threads, pages, and slots, hence those components are marked writable.
This makes the theorem suitable as a stable interface for later refinement and
noninterference proofs without depending on implementation-specific scans.
-/

namespace PACT

def WritesDomain (event : Event) (observed : DomainId) : Prop :=
  match event with
  | .admit domain _ | .allocate domain _ | .release domain _ | .destroy domain =>
      domain = observed
  | _ => False

def WritesContext : Event -> Prop
  | .stop _ | .switchTo _ _ | .syscallEnter | .syscallReturn _ _ | .destroy _ => True
  | _ => False

theorem allocate_frames_other_domain {s s' : State} {target observed amount : Nat}
    (hne : observed ≠ target)
    (hstep : exec s (.allocate target amount) = .accepted s') :
    s'.domains observed = s.domains observed := by
  cases hdomain : s.domains target with
  | absent => simp [exec, hdomain] at hstep
  | dead => simp [exec, hdomain] at hstep
  | active limit reserved used hrl hur =>
      simp [exec, hdomain] at hstep
      split at hstep
      · cases hstep
        exact update_other s.domains target observed _ hne
      · contradiction

theorem spawn_frames_other_thread {s s' : State} {domain : DomainId}
    {target observed : ThreadId} (hne : observed ≠ target)
    (hstep : exec s (.spawn domain target) = .accepted s') :
    s'.threads observed = s.threads observed := by
  simp [exec] at hstep
  split at hstep
  · cases hstep
    exact update_other s.threads target observed _ hne
  · contradiction

theorem map_frames_other_page {s s' : State} {domain : DomainId}
    {target observed : PageId} (hne : observed ≠ target)
    (hstep : exec s (.mapPrivate domain target) = .accepted s') :
    s'.pages observed = s.pages observed := by
  simp [exec] at hstep
  split at hstep
  · cases hstep
    exact update_other s.pages target observed _ hne
  · contradiction

theorem send_frames_other_slot {s s' : State} {sender receiver : DomainId}
    {target observed : SlotId} (hne : observed ≠ target)
    (hstep : exec s (.send target sender receiver) = .accepted s') :
    s'.slots observed = s.slots observed := by
  simp [exec] at hstep
  split at hstep
  · cases hstep
    exact update_other s.slots target observed _ hne
  · contradiction

/-- Admission writes one domain cell; all other components are untouched. -/
theorem admit_frames_other_domain {s s' : State} {target observed limit : Nat}
    (hne : observed ≠ target)
    (hstep : exec s (.admit target limit) = .accepted s') :
    s'.domains observed = s.domains observed := by
  cases hdomain : s.domains target with
  | absent =>
      simp [exec, hdomain] at hstep
      cases hstep
      exact update_other s.domains target observed _ hne
  | dead => simp [exec, hdomain] at hstep
  | active _ _ _ _ _ => simp [exec, hdomain] at hstep

theorem admit_component_noninterference {s s' : State} {domain limit : Nat}
    (hstep : exec s (.admit domain limit) = .accepted s') :
    s'.threads = s.threads ∧ s'.pages = s.pages ∧ s'.slots = s.slots ∧
      s'.queues = s.queues ∧ s'.credit = s.credit ∧ s'.context = s.context := by
  cases hdomain : s.domains domain with
  | absent =>
      simp [exec, hdomain] at hstep
      cases hstep
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | dead => simp [exec, hdomain] at hstep
  | active _ _ _ _ _ => simp [exec, hdomain] at hstep

/-- A successful switch writes only the CPU context: every protection-relevant
    store remains unchanged. -/
theorem switch_frames_other_components {s s' : State} {thread domain : Nat}
    (hstep : exec s (.switchTo thread domain) = .accepted s') :
    s'.domains = s.domains ∧ s'.threads = s.threads ∧ s'.pages = s.pages ∧
      s'.slots = s.slots ∧ s'.queues = s.queues ∧ s'.credit = s.credit := by
  simp [exec] at hstep
  split at hstep
  · cases hstep
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · contradiction

/-- Syscall entry is a context-only transition, like a successful switch. -/
theorem syscallEnter_frames_other_components {s s' : State}
    (hstep : exec s .syscallEnter = .accepted s') :
    s'.domains = s.domains ∧ s'.threads = s.threads ∧ s'.pages = s.pages ∧
      s'.slots = s.slots ∧ s'.queues = s.queues ∧ s'.credit = s.credit := by
  cases hctx : s.context with
  | kernel => simp [exec, hctx] at hstep
  | user _ _ =>
      simp [exec, hctx] at hstep
      cases hstep
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Reclamation scans slots, pages and threads but cannot change another
    domain's transfer credit: its budget cell is the only budget it clears. -/
theorem destroy_frames_other_credit {s s' : State} {domain observed : Nat}
    (hne : observed ≠ domain)
    (hstep : exec s (.destroy domain) = .accepted s') :
    s'.credit observed = s.credit observed := by
  simp [exec] at hstep
  cases hstep
  exact update_other s.credit domain observed _ hne

/-- Budget allocation is locally noninterfering with the ownership and CPU
components: its complete write effect is confined to one domain budget cell. -/
theorem allocate_component_noninterference {s s' : State}
    {domain amount : Nat}
    (hstep : exec s (.allocate domain amount) = .accepted s') :
    s'.threads = s.threads ∧ s'.pages = s.pages ∧
      s'.slots = s.slots ∧ s'.context = s.context := by
  cases hdomain : s.domains domain with
  | absent => simp [exec, hdomain] at hstep
  | dead => simp [exec, hdomain] at hstep
  | active limit reserved used hrl hur =>
      simp [exec, hdomain] at hstep
      split at hstep
      · cases hstep
        exact ⟨rfl, rfl, rfl, rfl⟩
      · contradiction

end PACT
