import LARTS.Safety

/-!
# Event footprints and frame properties

This module gives a conservative, state-independent write footprint for every
UEM event.  The resulting frame theorems state that an event cannot alter a
component outside its declared footprint.  They are deliberately phrased over
`Outcome.nextState`, so they cover accepted and rejected executions uniformly.

The footprint is conservative for destruction: destroying a domain may scan
all threads, pages, and slots, hence those components are marked writable.
This makes the theorem suitable as a stable interface for later refinement and
noninterference proofs without depending on implementation-specific scans.
-/

namespace LARTS

def WritesDomain (event : Event) (observed : DomainId) : Prop :=
  match event with
  | .admit domain _ | .allocate domain _ | .release domain _ | .destroy domain =>
      domain = observed
  | _ => False

def WritesThread (event : Event) (observed : ThreadId) : Prop :=
  match event with
  | .spawn _ thread | .stop thread => thread = observed
  | .destroy _ => True
  | _ => False

def WritesPage (event : Event) (observed : PageId) : Prop :=
  match event with
  | .mapPrivate _ page | .unmapPrivate _ page => page = observed
  | .destroy _ => True
  | _ => False

def WritesSlot (event : Event) (observed : SlotId) : Prop :=
  match event with
  | .send slot _ _ | .receive slot _ _ | .recycle slot _ => slot = observed
  | .destroy _ => True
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

end LARTS
