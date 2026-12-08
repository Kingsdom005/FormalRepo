import PACT.MiniC

/-!
# Pattern: a reusable refinement-pattern theorem

The six discharged paths share one proof schema: a concrete step function,
an abstract event, a forward-simulation lemma, a rejection lemma and the fact
that a rejected concrete step is a no-op.  `csend_trace_lifts` and
`mixed_trace_lifts` in `PACT.MiniC` each repeat the same trace induction over
that schema.

This module factors the induction out once.  `RefinementPattern` packages the
three obligations; `pattern_iter_lifts` proves that ANY pattern satisfying
them lifts finite concrete executions to well-formed abstract executions.
Each of the six paths is then given as an instance derived from its already
checked lemmas, so the generic theorem covers all six without re-proving the
induction.

This is the machine-checked counterpart of the methodological claim that the
refinement argument is a *pattern*, not six ad hoc proofs.
-/

namespace PACT

/-- The three obligations that every discharged path satisfies. -/
structure RefinementPattern where
  cstep : CState -> CState × Bool
  event : Event
  -- A successful concrete step has a matching abstract accepting step.
  step_simulates : ∀ {c c' : CState} {s : State},
    R_C c s -> cstep c = (c', true) ->
      ∃ s', exec s event = .accepted s' ∧ R_C c' s'
  -- A rejected concrete step forces the abstract step to reject.
  step_rejects : ∀ {c : CState} {s : State},
    R_C c s -> cstep c = (c, false) -> exec s event = .rejected
  -- A rejected concrete step leaves the concrete state unchanged.
  step_reject_noop : ∀ {c c' : CState}, cstep c = (c', false) -> c' = c

---------------------------------------------------------------------------
-- The generic iteration theorem
---------------------------------------------------------------------------

/-- Concrete iteration of one pattern. -/
def patternIterC (p : RefinementPattern) (c : CState) : Nat -> CState
  | 0 => c
  | n + 1 => patternIterC p (p.cstep c).1 n

/-- Abstract iteration of one pattern. -/
def patternIterA (p : RefinementPattern) (s : State) : Nat -> State
  | 0 => s
  | n + 1 => patternIterA p (Outcome.nextState s (exec s p.event)) n

/-- Generic lift: any refinement pattern preserves the correspondence and
    well-formedness over an arbitrary finite number of steps.  This single
    induction replaces the per-path inductions in `PACT.MiniC`. -/
theorem pattern_iter_lifts (p : RefinementPattern) {c : CState} {s : State}
    (hrc : R_C c s) (hwf : WellFormed s) (n : Nat) :
    R_C (patternIterC p c n) (patternIterA p s n) ∧
      WellFormed (patternIterA p s n) := by
  induction n generalizing c s with
  | zero => exact ⟨hrc, hwf⟩
  | succ n ih =>
      simp only [patternIterC, patternIterA]
      cases hstep : p.cstep c with
      | mk c' flag =>
          cases flag with
          | false =>
              have hnoop : c' = c := p.step_reject_noop hstep
              subst c'
              have hrej : exec s p.event = .rejected := p.step_rejects hrc hstep
              have hnext : Outcome.nextState s (exec s p.event) = s := by
                rw [hrej]
                rfl
              rw [hnext]
              exact ih hrc hwf
          | true =>
              let ⟨s', haccept, hrc'⟩ := p.step_simulates hrc hstep
              have hwf' : WellFormed s' := accepted_preserves_wellFormed hwf haccept
              have hnext : Outcome.nextState s (exec s p.event) = s' := by
                rw [haccept]
                rfl
              rw [hnext]
              exact ih hrc' hwf'

/-- A pattern makes the single accepted step explicit as a theorem. -/
theorem pattern_step_simulates (p : RefinementPattern) {c c' : CState} {s : State}
    (hrc : R_C c s) (hstep : p.cstep c = (c', true)) :
    ∃ s', exec s p.event = .accepted s' ∧ R_C c' s' :=
  p.step_simulates hrc hstep

/-- A pattern makes the single rejected step explicit as a theorem. -/
theorem pattern_step_rejects (p : RefinementPattern) {c : CState} {s : State}
    (hrc : R_C c s) (hstep : p.cstep c = (c, false)) :
    exec s p.event = .rejected :=
  p.step_rejects hrc hstep

---------------------------------------------------------------------------
-- The six instances, derived from the already checked lemmas
---------------------------------------------------------------------------

/-- Rejection no-op for a guard-driven step `if G then (E,true) else (c,false)`.
    This is proved once generically and reused by the guarded paths. -/
theorem guarded_reject_noop (G : CState -> Prop) [DecidablePred G]
    (E : CState -> CState) {c c' : CState}
    (h : (if G c then (E c, true) else (c, false)) = (c', false)) : c' = c := by
  by_cases hg : G c
  · simp [hg] at h
  · simp [hg] at h
    cases h
    rfl

/-- Rejection no-op via an explicit rewrite of the step to the guarded form. -/
theorem reject_noop_of_guarded (f : CState -> CState × Bool) (G : CState -> Prop)
    [DecidablePred G] (E : CState -> CState)
    (hf : ∀ c, f c = (if G c then (E c, true) else (c, false)))
    {c c' : CState} (h : f c = (c', false)) : c' = c := by
  rw [hf c] at h
  exact guarded_reject_noop G E h

/-- Instance 1: bounded slot transfer. -/
def sendPattern (slot : SlotId) (sender receiver : DomainId) : RefinementPattern where
  cstep := fun c => cstep c slot sender receiver
  event := .send slot sender receiver
  step_simulates := by
    intro c c' s hrc hstep
    exact csend_step_simulates hrc hstep
  step_rejects := by
    intro c s hrc hstep
    exact csend_reject_no_successor hrc hstep
  step_reject_noop := by
    intro c c' h
    by_cases hg : CGuard c slot sender receiver
    · simp [cstep, hg] at h
    · simp [cstep, hg] at h
      exact h.symm

/-- Instance 2: private mapping. -/
def mapPattern (domain : DomainId) (page : PageId) : RefinementPattern where
  cstep := fun c => cmap c domain page
  event := .mapPrivate domain page
  step_simulates := by
    intro c c' s hrc hstep
    exact cmap_step_simulates hrc hstep
  step_rejects := by
    intro c s hrc hstep
    exact cmap_reject_no_successor hrc hstep
  step_reject_noop := by
    intro c c' h
    by_cases hg : CMapGuard c domain page
    · simp [cmap, hg] at h
    · simp [cmap, hg] at h
      exact h.symm

/-- Instance 3: admission. -/
def admitPattern (domain : DomainId) (limit : Nat) : RefinementPattern where
  cstep := fun c => cadmit c domain limit
  event := .admit domain limit
  step_simulates := by
    intro c c' s hrc hstep
    exact cadmit_step_simulates hrc hstep
  step_rejects := by
    intro c s hrc hstep
    exact cadmit_reject_no_successor hrc hstep
  step_reject_noop := by
    intro c c' h
    cases hdom : c.domains domain with
    | absent => simp [cadmit, hdom] at h
    | active _ _ _ _ _ =>
        simp [cadmit, hdom] at h
        exact h.symm
    | dead =>
        simp [cadmit, hdom] at h
        exact h.symm

/-- Instance 4: scheduling switch. -/
def switchPattern (thread : ThreadId) (domain : DomainId) : RefinementPattern where
  cstep := fun c => cswitch c thread domain
  event := .switchTo thread domain
  step_simulates := by
    intro c c' s hrc hstep
    exact cswitch_step_simulates hrc hstep
  step_rejects := by
    intro c s hrc hstep
    exact cswitch_reject_no_successor hrc hstep
  step_reject_noop := by
    intro c c' h
    by_cases hg : CSwitchGuard c thread domain
    · simp [cswitch, hg] at h
    · simp [cswitch, hg] at h
      exact h.symm

/-- Instance 5: syscall entry. -/
def syscallPattern : RefinementPattern where
  cstep := fun c => csyscallEnter c
  event := .syscallEnter
  step_simulates := by
    intro c c' s hrc hstep
    exact csyscallEnter_step_simulates hrc hstep
  step_rejects := by
    intro c s hrc hstep
    exact csyscallEnter_reject_no_successor hrc hstep
  step_reject_noop := by
    intro c c' h
    cases hctx : c.ctx with
    | kernel =>
        simp [csyscallEnter, hctx] at h
        exact h.symm
    | user _ _ => simp [csyscallEnter, hctx] at h

/-- Instance 6: reclamation is unguarded, so a rejection is impossible. -/
def destroyPattern (domain : DomainId) : RefinementPattern where
  cstep := fun c => (cdestroy c domain, true)
  event := .destroy domain
  step_simulates := by
    intro c c' s hrc hstep
    have hc : c' = cdestroy c domain := by
      cases hstep
      rfl
    subst c'
    exact cdestroy_step_simulates (domain := domain) hrc
  step_rejects := by
    intro c s hrc hstep
    simp at hstep
  step_reject_noop := by
    intro c c' h
    simp at h

/-- The generic theorem applies to every instance: here the six paths are
    instantiated at once as one quantified statement. -/
theorem six_paths_lift (slot : SlotId) (sender receiver domain : DomainId)
    (page : PageId) (thread : ThreadId) (limit : Nat)
    {c : CState} {s : State} (hrc : R_C c s) (hwf : WellFormed s) (n : Nat) :
    R_C (patternIterC (sendPattern slot sender receiver) c n)
        (patternIterA (sendPattern slot sender receiver) s n) ∧
    R_C (patternIterC (mapPattern domain page) c n)
        (patternIterA (mapPattern domain page) s n) ∧
    R_C (patternIterC (admitPattern domain limit) c n)
        (patternIterA (admitPattern domain limit) s n) ∧
    R_C (patternIterC (switchPattern thread domain) c n)
        (patternIterA (switchPattern thread domain) s n) ∧
    R_C (patternIterC syscallPattern c n) (patternIterA syscallPattern s n) ∧
    R_C (patternIterC (destroyPattern domain) c n)
        (patternIterA (destroyPattern domain) s n) := by
  exact ⟨(pattern_iter_lifts (sendPattern slot sender receiver) hrc hwf n).1,
    (pattern_iter_lifts (mapPattern domain page) hrc hwf n).1,
    (pattern_iter_lifts (admitPattern domain limit) hrc hwf n).1,
    (pattern_iter_lifts (switchPattern thread domain) hrc hwf n).1,
    (pattern_iter_lifts syscallPattern hrc hwf n).1,
    (pattern_iter_lifts (destroyPattern domain) hrc hwf n).1⟩

end PACT
