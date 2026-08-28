import LARTS.Semantics

/-!
# Safety properties and trace induction

`WellFormed` contains the cross-component obligations that cannot be enforced
by a single algebraic data type.  The central theorem proves that every
accepted executable transition preserves them.  Local ownership and budget
properties are theorems of the typed representation in `LARTS.Core`.
-/

namespace LARTS

def ThreadsActive (s : State) : Prop :=
  ∀ thread domain,
    s.threads thread = some domain -> isActive (s.domains domain) = true

def ContextConsistent (s : State) : Prop :=
  match s.context with
  | .kernel => True
  | .user thread domain =>
      s.threads thread = some domain /\ isActive (s.domains domain) = true

structure WellFormed (s : State) : Prop where
  threadsActive : ThreadsActive s
  contextConsistent : ContextConsistent s

theorem initial_wellFormed : WellFormed State.initial := by
  constructor
  · intro thread domain hthread
    simp [State.initial] at hthread
  · simp [ContextConsistent, State.initial]

theorem active_not_dead {state : DomainState}
    (hactive : isActive state = true) : state ≠ .dead := by
  cases state <;> simp [isActive] at hactive ⊢

theorem context_thread_active {s : State} (hwf : WellFormed s)
    {thread : ThreadId} {domain : DomainId}
    (hcontext : s.context = .user thread domain) :
    s.threads thread = some domain ∧ isActive (s.domains domain) = true := by
  have h := hwf.contextConsistent
  simp [ContextConsistent, hcontext] at h
  exact h

theorem destroy_reclaims_threads (s : State) (domain : DomainId) (thread : ThreadId) :
    (clearDomainThread s.threads domain) thread ≠ some domain := by
  by_cases h : s.threads thread = some domain
  · simp [clearDomainThread, h]
  · simp [clearDomainThread, h]

theorem destroy_reclaims_pages (s : State) (domain : DomainId) (page : PageId) :
    ¬ pageBelongsTo (clearDomainPage domain (s.pages page)) domain := by
  cases howner : s.pages page with
  | free => simp [clearDomainPage, pageBelongsTo]
  | kernel => simp [clearDomainPage, pageBelongsTo]
  | privatePage owner =>
      by_cases h : owner = domain
      · simp [clearDomainPage, pageBelongsTo, h]
      · simp [clearDomainPage, pageBelongsTo, h]
  | sharedPage members =>
      by_cases h : members.contains domain = true
      · simp [clearDomainPage, pageBelongsTo, h]
      · simp [clearDomainPage, pageBelongsTo, h]

theorem destroy_reclaims_slots (s : State) (domain : DomainId) (slot : SlotId) :
    ¬ slotMentions (clearDomainSlot domain (s.slots slot)) domain := by
  cases howner : s.slots slot with
  | free => simp [clearDomainSlot, slotMentions]
  | held owner =>
      by_cases h : owner = domain
      · simp [clearDomainSlot, slotMentions, h]
      · simp [clearDomainSlot, slotMentions, h]
  | inTransit sender receiver =>
      by_cases hs : sender = domain
      · simp [clearDomainSlot, slotMentions, hs]
      · by_cases hr : receiver = domain
        · simp [clearDomainSlot, slotMentions, hs, hr]
        · simp [clearDomainSlot, slotMentions, hs, hr]

theorem destroy_establishes_reclamation (s : State) (domain : DomainId) :
    let s' := (exec s (.destroy domain)).nextState s
    s'.domains domain = .dead ∧
      (∀ thread, s'.threads thread ≠ some domain) ∧
      (∀ page, ¬ pageBelongsTo (s'.pages page) domain) ∧
      (∀ slot, ¬ slotMentions (s'.slots slot) domain) := by
  dsimp [exec, Outcome.nextState]
  constructor
  · simp
  constructor
  · exact destroy_reclaims_threads s domain
  constructor
  · exact destroy_reclaims_pages s domain
  · exact destroy_reclaims_slots s domain

theorem syscall_entry_closes_privilege {s s' : State}
    (hstep : exec s .syscallEnter = .accepted s') :
    s'.context = .kernel := by
  cases hcontext : s.context <;> simp [exec, hcontext] at hstep
  subst s'
  rfl

theorem syscall_return_is_bound {s s' : State} {thread : ThreadId} {domain : DomainId}
    (hstep : exec s (.syscallReturn thread domain) = .accepted s') :
    s'.context = .user thread domain ∧
      s'.threads thread = some domain ∧ isActive (s'.domains domain) = true := by
  simp [exec] at hstep
  split at hstep
  · cases hstep
    simp_all
  · contradiction

theorem replace_domain_by_active_preserves (s : State) (domain : DomainId)
    (replacement : DomainState) (hreplacement : isActive replacement = true)
    (hwf : WellFormed s) :
    WellFormed { s with domains := update s.domains domain replacement } := by
  constructor
  · intro thread owner hthread
    by_cases heq : owner = domain
    · subst owner
      simp [update, hreplacement]
    · have hold := hwf.threadsActive thread owner hthread
      simp [update, heq]
      exact hold
  · cases hcontext : s.context with
    | kernel => exact True.intro
    | user thread owner =>
        have hold := hwf.contextConsistent
        simp [ContextConsistent, hcontext] at hold
        unfold ContextConsistent
        constructor
        · exact hold.1
        · by_cases heq : owner = domain
          · subst owner
            simp [update, hreplacement]
          · simp [update, heq]
            exact hold.2

/- The preservation proof is intentionally factored through the executable
   function, so the implementation exercised by `#eval` is exactly the
   semantics covered by the theorem. -/
theorem accepted_preserves_wellFormed {s s' : State} {event : Event}
    (hwf : WellFormed s) (hstep : exec s event = .accepted s') :
    WellFormed s' := by
  cases event with
  | admit domain limit =>
      cases hdomain : s.domains domain with
      | absent =>
          simp [exec, hdomain] at hstep
          cases hstep
          apply replace_domain_by_active_preserves
          · simp [isActive]
          · exact hwf
      | active limit' reserved used hrl hur =>
          simp [exec, hdomain] at hstep
      | dead =>
          simp [exec, hdomain] at hstep
  | spawn domain thread =>
      simp [exec] at hstep
      split at hstep
      · rename_i hguard
        cases hstep
        have hactive : isActive (s.domains domain) = true := hguard.1
        have hempty : s.threads thread = none := hguard.2
        constructor
        · intro candidate owner hthread
          by_cases heq : candidate = thread
          · subst candidate
            simp [update] at hthread
            cases hthread
            exact hactive
          · simp [update, heq] at hthread
            exact hwf.threadsActive candidate owner hthread
        · cases hcontext : s.context with
          | kernel => exact True.intro
          | user running owner =>
              have hold := hwf.contextConsistent
              simp [ContextConsistent, hcontext] at hold
              unfold ContextConsistent
              constructor
              · by_cases heq : running = thread
                · subst running
                  rw [hold.1] at hempty
                  contradiction
                · simp [update, heq]
                  exact hold.1
              · exact hold.2
      · contradiction
  | stop thread =>
      cases hthread : s.threads thread with
      | none => simp [exec, hthread] at hstep
      | some owner =>
          simp [exec, hthread] at hstep
          cases hstep
          constructor
          · intro candidate domain hcandidate
            by_cases heq : candidate = thread
            · subst candidate
              simp [update] at hcandidate
            · simp [update, heq] at hcandidate
              exact hwf.threadsActive candidate domain hcandidate
          · cases hcontext : s.context with
            | kernel => exact True.intro
            | user running domain =>
                by_cases heq : running = thread
                · simp [ContextConsistent, clearDomainContext, hcontext, heq]
                · have hold := hwf.contextConsistent
                  simp [ContextConsistent, hcontext] at hold
                  unfold ContextConsistent
                  simp [hcontext, heq, update]
                  exact hold
  | allocate domain amount =>
      cases hdomain : s.domains domain with
      | absent => simp [exec, hdomain] at hstep
      | dead => simp [exec, hdomain] at hstep
      | active limit reserved used hrl hur =>
          simp [exec, hdomain] at hstep
          split at hstep
          · rename_i hcap
            cases hstep
            apply replace_domain_by_active_preserves
            · simp [isActive]
            · exact hwf
          · contradiction
  | release domain amount =>
      cases hdomain : s.domains domain with
      | absent => simp [exec, hdomain] at hstep
      | dead => simp [exec, hdomain] at hstep
      | active limit reserved used hrl hur =>
          simp [exec, hdomain] at hstep
          split at hstep
          · cases hstep
            apply replace_domain_by_active_preserves
            · simp [isActive]
            · exact hwf
          · contradiction
  | mapPrivate domain page =>
      simp [exec] at hstep
      split at hstep
      · cases hstep
        constructor
        · exact hwf.threadsActive
        · exact hwf.contextConsistent
      · contradiction
  | unmapPrivate domain page =>
      simp [exec] at hstep
      split at hstep
      · cases hstep
        constructor
        · exact hwf.threadsActive
        · exact hwf.contextConsistent
      · contradiction
  | send slot sender receiver =>
      simp [exec] at hstep
      split at hstep
      · cases hstep
        constructor
        · exact hwf.threadsActive
        · exact hwf.contextConsistent
      · contradiction
  | receive slot sender receiver =>
      simp [exec] at hstep
      split at hstep
      · cases hstep
        constructor
        · exact hwf.threadsActive
        · exact hwf.contextConsistent
      · contradiction
  | recycle slot domain =>
      simp [exec] at hstep
      split at hstep
      · cases hstep
        constructor
        · exact hwf.threadsActive
        · exact hwf.contextConsistent
      · contradiction
  | switchTo thread domain =>
      simp [exec] at hstep
      split at hstep
      · rename_i hguard
        cases hstep
        constructor
        · exact hwf.threadsActive
        · exact hguard
      · contradiction
  | syscallEnter =>
      cases hcontext : s.context with
      | kernel => simp [exec, hcontext] at hstep
      | user thread domain =>
          simp [exec, hcontext] at hstep
          cases hstep
          constructor
          · exact hwf.threadsActive
          · exact True.intro
  | syscallReturn thread domain =>
      simp [exec] at hstep
      split at hstep
      · rename_i hguard
        cases hstep
        constructor
        · exact hwf.threadsActive
        · exact hguard
      · contradiction
  | destroy domain =>
      simp [exec] at hstep
      cases hstep
      constructor
      · intro thread owner hthread
        by_cases heq : owner = domain
        · subst owner
          exact False.elim ((destroy_reclaims_threads s domain thread) hthread)
        · have hold : s.threads thread = some owner := by
            by_cases hcleared : s.threads thread = some domain
            · simp [clearDomainThread, hcleared] at hthread
            · simp [clearDomainThread, hcleared] at hthread
              exact hthread
          have hactive := hwf.threadsActive thread owner hold
          simp [update, heq, hactive]
      · cases hcontext : s.context with
        | kernel => exact True.intro
        | user thread owner =>
            by_cases heq : owner = domain
            · simp [ContextConsistent, clearDomainContext, hcontext, heq]
            · have hold := hwf.contextConsistent
              simp [ContextConsistent, hcontext] at hold
              unfold ContextConsistent
              simp [clearDomainContext, heq, clearDomainThread, hold.1,
                update, hold.2]

theorem step_preserves_wellFormed (s : State) (event : Event)
    (hwf : WellFormed s) :
    WellFormed ((exec s event).nextState s) := by
  cases hresult : exec s event with
  | accepted next =>
      exact accepted_preserves_wellFormed hwf hresult
  | rejected =>
      exact hwf

theorem run_preserves_wellFormed (events : List Event) (s : State)
    (hwf : WellFormed s) :
    WellFormed (run s events) := by
  induction events generalizing s with
  | nil => exact hwf
  | cons event rest ih =>
      simp only [run]
      exact ih _ (step_preserves_wellFormed s event hwf)

theorem all_reachable_states_wellFormed (events : List Event) :
    WellFormed (run State.initial events) :=
  run_preserves_wellFormed events State.initial initial_wellFormed

end LARTS
