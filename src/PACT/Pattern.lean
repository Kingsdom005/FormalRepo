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

/-- Instance 7: bounded channel receipt.  This path was NOT among the six
    isolation-critical concerns used to derive the pattern.  It is added here
    solely to test extensibility: the pattern structure and its generic lift
    theorem are unchanged, and the new path is derived from two freshly proved
    MiniC lemmas exactly like the original six. -/
def receivePattern (slot : SlotId) (sender receiver : DomainId) : RefinementPattern where
  cstep := fun c => creceive c slot sender receiver
  event := .receive slot sender receiver
  step_simulates := by
    intro c c' s hrc hstep
    exact creceive_step_simulates hrc hstep
  step_rejects := by
    intro c s hrc hstep
    exact creceive_reject_no_successor hrc hstep
  step_reject_noop := by
    intro c c' h
    by_cases hg : CReceiveGuard c slot sender receiver
    · simp [creceive, hg] at h
    · simp [creceive, hg] at h
      exact h.symm

/-- Extensibility theorem: a seventh path, not used to design the pattern,
    still satisfies the same three obligations and lifts through the SAME
    generic induction.  This is the machine-checked rebuttal to the objection
    that `RefinementPattern` merely repackages the six proofs it was built
    from: the abstraction has predictive power over a new path. -/
theorem pattern_extends_to_new_path (slot : SlotId) (sender receiver : DomainId)
    {c : CState} {s : State} (hrc : R_C c s) (hwf : WellFormed s) (n : Nat) :
    R_C (patternIterC (receivePattern slot sender receiver) c n)
        (patternIterA (receivePattern slot sender receiver) s n) ∧
      WellFormed (patternIterA (receivePattern slot sender receiver) s n) :=
  pattern_iter_lifts (receivePattern slot sender receiver) hrc hwf n

---------------------------------------------------------------------------
-- Minimality: each of the three obligations is used by the generic proof
---------------------------------------------------------------------------

/-- Minimality witness: a reject step with a visible side effect is not a
    no-op.  Take a state whose slot is not free and a step that clears it while
    reporting rejection.  The successor differs from the input at that slot. -/
theorem reject_with_side_effect_is_not_noop (slot : SlotId) (c : CState)
    (hfree : c.hdr slot ≠ .free) :
    let f : CState -> CState × Bool :=
      fun x => ({ x with hdr := update x.hdr slot .free }, false)
    ∃ c', f c = (c', false) ∧ c' ≠ c := by
  dsimp
  refine ⟨{ c with hdr := update c.hdr slot .free }, rfl, ?_⟩
  intro heq
  have hslot0 := congrArg (fun x : CState => x.hdr slot) heq
  simp at hslot0
  exact hfree hslot0.symm

/-- Why `step_reject_noop` cannot be dropped: the premise of `step_rejects`
    already assumes the no-op shape `f c = (c, false)`.  A step with a side
    effect cannot satisfy that premise, so without a separate no-op field the
    rejection branch of the generic lift has no sound basis. -/
theorem reject_premise_requires_noop (f : CState -> CState × Bool)
    (hbad : ∃ c c', f c = (c', false) ∧ c' ≠ c) :
    ∃ c, ¬ f c = (c, false) := by
  let ⟨c, c', hstep, hne⟩ := hbad
  refine ⟨c, ?_⟩
  intro hc
  have hpair : (c', false) = (c, false) := by
    rw [← hstep, hc]
  have hcc : c' = c := congrArg Prod.fst hpair
  exact hne hcc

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

---------------------------------------------------------------------------
-- The remaining seven event constructors: same obligations, no new induction
---------------------------------------------------------------------------

/-- Instance 8: thread creation in an active domain. -/
def spawnPattern (domain : DomainId) (thread : ThreadId) : RefinementPattern where
  cstep := fun c => cspawn c domain thread
  event := .spawn domain thread
  step_simulates := by
    intro c c' s hrc hstep
    exact cspawn_step_simulates hrc hstep
  step_rejects := by
    intro c s hrc hstep
    exact cspawn_reject_no_successor hrc hstep
  step_reject_noop := by
    intro c c' h
    by_cases hg : CSpawnGuard c domain thread
    · simp [cspawn, hg] at h
    · simp [cspawn, hg] at h
      exact h.symm

/-- Instance 9: thread stop. -/
def stopPattern (thread : ThreadId) : RefinementPattern where
  cstep := fun c => cstop c thread
  event := .stop thread
  step_simulates := by
    intro c c' s hrc hstep
    exact cstop_step_simulates hrc hstep
  step_rejects := by
    intro c s hrc hstep
    exact cstop_reject_no_successor hrc hstep
  step_reject_noop := by
    intro c c' h
    cases ht : c.threads thread with
    | none => simp [cstop, ht] at h; exact h.symm
    | some _ => simp [cstop, ht] at h

/-- Instance 10: budget allocation. -/
def allocatePattern (domain : DomainId) (amount : Nat) : RefinementPattern where
  cstep := fun c => callocate c domain amount
  event := .allocate domain amount
  step_simulates := by
    intro c c' s hrc hstep
    exact callocate_step_simulates hrc hstep
  step_rejects := by
    intro c s hrc hstep
    exact callocate_reject_no_successor hrc hstep
  step_reject_noop := by
    intro c c' h
    cases hdom : c.domains domain with
    | active limit reserved used hrl hur =>
        by_cases hcap : used + amount ≤ reserved
        · simp [callocate, hdom, hcap] at h
        · simp [callocate, hdom, hcap] at h
          exact h.symm
    | absent => simp [callocate, hdom] at h; exact h.symm
    | dead => simp [callocate, hdom] at h; exact h.symm

/-- Instance 11: budget release. -/
def releasePattern (domain : DomainId) (amount : Nat) : RefinementPattern where
  cstep := fun c => crelease c domain amount
  event := .release domain amount
  step_simulates := by
    intro c c' s hrc hstep
    exact crelease_step_simulates hrc hstep
  step_rejects := by
    intro c s hrc hstep
    exact crelease_reject_no_successor hrc hstep
  step_reject_noop := by
    intro c c' h
    cases hdom : c.domains domain with
    | active limit reserved used hrl hur =>
        by_cases hcap : amount ≤ used
        · simp [crelease, hdom, hcap] at h
        · simp [crelease, hdom, hcap] at h
          exact h.symm
    | absent => simp [crelease, hdom] at h; exact h.symm
    | dead => simp [crelease, hdom] at h; exact h.symm

/-- Instance 12: private page unmapping. -/
def unmapPattern (domain : DomainId) (page : PageId) : RefinementPattern where
  cstep := fun c => cunmap c domain page
  event := .unmapPrivate domain page
  step_simulates := by
    intro c c' s hrc hstep
    exact cunmap_step_simulates hrc hstep
  step_rejects := by
    intro c s hrc hstep
    exact cunmap_reject_no_successor hrc hstep
  step_reject_noop := by
    intro c c' h
    by_cases hg : CUnmapGuard c domain page
    · simp [cunmap, hg] at h
    · simp [cunmap, hg] at h
      exact h.symm

/-- Instance 13: slot recycling. -/
def recyclePattern (domain : DomainId) (slot : SlotId) : RefinementPattern where
  cstep := fun c => crecycle c domain slot
  event := .recycle slot domain
  step_simulates := by
    intro c c' s hrc hstep
    exact crecycle_step_simulates hrc hstep
  step_rejects := by
    intro c s hrc hstep
    exact crecycle_reject_no_successor hrc hstep
  step_reject_noop := by
    intro c c' h
    by_cases hg : CRecycleGuard c domain slot
    · simp [crecycle, hg] at h
    · simp [crecycle, hg] at h
      exact h.symm

/-- Instance 14: syscall return. -/
def syscallReturnPattern (thread : ThreadId) (domain : DomainId) : RefinementPattern where
  cstep := fun c => csyscallReturn c thread domain
  event := .syscallReturn thread domain
  step_simulates := by
    intro c c' s hrc hstep
    exact csyscallReturn_step_simulates hrc hstep
  step_rejects := by
    intro c s hrc hstep
    exact csyscallReturn_reject_no_successor hrc hstep
  step_reject_noop := by
    intro c c' h
    by_cases hg : CReturnGuard c thread domain
    · simp [csyscallReturn, hg] at h
    · simp [csyscallReturn, hg] at h
      exact h.symm

/-- All remaining seven constructors lift through the SAME generic induction.
    Together with `six_paths_lift` and `receivePattern`, this covers every
    constructor of `Event` with a discharged refinement pattern. -/
theorem remaining_seven_paths_lift
    (slot : SlotId) (sender receiver domain : DomainId)
    (page : PageId) (thread : ThreadId) (amount : Nat)
    {c : CState} {s : State} (hrc : R_C c s) (hwf : WellFormed s) (n : Nat) :
    R_C (patternIterC (spawnPattern domain thread) c n)
        (patternIterA (spawnPattern domain thread) s n) ∧
    R_C (patternIterC (stopPattern thread) c n)
        (patternIterA (stopPattern thread) s n) ∧
    R_C (patternIterC (allocatePattern domain amount) c n)
        (patternIterA (allocatePattern domain amount) s n) ∧
    R_C (patternIterC (releasePattern domain amount) c n)
        (patternIterA (releasePattern domain amount) s n) ∧
    R_C (patternIterC (unmapPattern domain page) c n)
        (patternIterA (unmapPattern domain page) s n) ∧
    R_C (patternIterC (recyclePattern domain slot) c n)
        (patternIterA (recyclePattern domain slot) s n) ∧
    R_C (patternIterC (syscallReturnPattern thread domain) c n)
        (patternIterA (syscallReturnPattern thread domain) s n) := by
  exact ⟨(pattern_iter_lifts (spawnPattern domain thread) hrc hwf n).1,
    (pattern_iter_lifts (stopPattern thread) hrc hwf n).1,
    (pattern_iter_lifts (allocatePattern domain amount) hrc hwf n).1,
    (pattern_iter_lifts (releasePattern domain amount) hrc hwf n).1,
    (pattern_iter_lifts (unmapPattern domain page) hrc hwf n).1,
    (pattern_iter_lifts (recyclePattern domain slot) hrc hwf n).1,
    (pattern_iter_lifts (syscallReturnPattern thread domain) hrc hwf n).1⟩

end PACT
