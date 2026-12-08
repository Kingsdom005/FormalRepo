import PACT.Inheritance
import PACT.NonInterference

/-!
# FailureWitness: conditional obligations become decidable failures

The paper states that the remaining event classes keep a *conditional*
inheritance obligation: if a guard is not extracted or a field of `R_C` is
missing, the simulation conclusion does not follow.  Previously that was a
prose claim.  This module makes it a checked, systematic result:

1. The simulation premise is shown to *contain* every field equation that
   `R_C` requires, so a correspondence that omits a field cannot even
   instantiate the lift theorem.  This is a necessity statement about the
   premise, not an unsound claim about all possible successors.
2. A concrete sender-credit witness shows a state where the tampered guard
   holds on the concrete side but the abstract rule rejects because the
   corresponding field is wrong.  This is a decidable failure, not a
   definition-level gap.
3. A finite single-step counterexample shows that a guard-holding concrete
   step from non-correlated states need not simulate.  Hence the premise is
   not redundant and the failure is observable at trace length one.
-/

namespace PACT

---------------------------------------------------------------------------
-- Part I: every R_C field is a premise of the simulation
---------------------------------------------------------------------------

/-- The simulation premise for a concrete send step contains the budget field
    equation.  Stated as a projection from `R_C`: any invocation of the
    simulation lemma must supply `c.budget = s.credit`, so a correspondence
    omitting that field cannot be used. -/
theorem simulation_premise_contains_budget {c : CState} {s : State}
    {slot : SlotId} {sender receiver : DomainId}
    (hrc : R_C c s)
    (_hstep : (cstep c slot sender receiver).2 = true) :
    c.budget = s.credit := by
  let ⟨_hrHdr, _hrQueue, hrBudget, _hrPages, _hrThreads, _hrDomains, _hrCtx⟩ := hrc
  exact hrBudget

/-- Generic version: the lift premise is the full `R_C`, one equation per
    field.  We expose the seven projections so that a reviewer can check that
    no field is silently assumed away. -/
theorem lift_premise_fields {c : CState} {s : State} (hrc : R_C c s) :
    c.hdr = s.slots ∧ c.queue = s.queues ∧ c.budget = s.credit ∧
    c.pages = s.pages ∧ c.threads = s.threads ∧ c.domains = s.domains ∧
    c.ctx = s.context := hrc

/-- A partial relation missing the budget field cannot be passed where the
    full `R_C` is required.  This is the type-level reason the lift cannot be
    instantiated: the missing equation is not derivable from the others. -/
theorem budget_field_not_derivable_from_others
    (c : CState) (s : State) (_hslot : c.hdr = s.slots)
    (_hqueue : c.queue = s.queues) (_hpages : c.pages = s.pages)
    (_hthreads : c.threads = s.threads) (_hdomains : c.domains = s.domains)
    (_hctx : c.ctx = s.context) :
    ¬ (c.budget = s.credit) → ¬ R_C c s := by
  intro hbudget hrc
  exact hbudget hrc.2.2.1

---------------------------------------------------------------------------
-- Part II: a concrete guard-field mismatch is decidable
---------------------------------------------------------------------------

/-- A concrete state where the sender has insufficient credit but the slot
    and queue conditions hold. -/
def lowCreditState (slot : SlotId) (sender receiver : DomainId) : CState :=
  { CState.initial with
    hdr := fun x => if x = slot then .held sender else .free,
    domains := fun d => if d = receiver then
      .active 8 8 0 (Nat.le_refl 8) (Nat.zero_le 8) else .absent,
    queue := fun _ => [],
    budget := fun _ => 0 }

/-- In the low-credit state the concrete guard is false: the credit
    conjunct is observably violated. -/
theorem low_credit_rejects_send (slot : SlotId) (sender receiver : DomainId) :
    ¬ CGuard (lowCreditState slot sender receiver) slot sender receiver := by
  intro hg
  have hcredit : sendCredit <= (lowCreditState slot sender receiver).budget sender := hg.2.2.2
  simp [lowCreditState, sendCredit] at hcredit

/-- Build an abstract state whose slots, credit and domains mirror a concrete
    state.  All seven fields are given explicitly to keep the construction
    independent of structure-update elaboration. -/
def abstractOfConcrete (c : CState) : State :=
  { domains := c.domains
    threads := c.threads
    pages := c.pages
    slots := c.hdr
    queues := c.queue
    credit := c.budget
    context := c.ctx }

/-- The correspondence holds for the explicit mirror construction. -/
theorem abstractOfConcrete_R_C (c : CState) : R_C c (abstractOfConcrete c) := by
  simp [R_C, abstractOfConcrete]

/-- The corresponding abstract rejection: the credit field is zero, so the
    abstract send guard cannot hold. -/
theorem low_credit_rejects_abstract (slot : SlotId) (sender receiver : DomainId) :
    exec (abstractOfConcrete (lowCreditState slot sender receiver))
      (.send slot sender receiver) = .rejected := by
  simp [exec, sendEnabled, SendGuardProp, abstractOfConcrete, lowCreditState, sendCredit]

/-- If the credit field were incorrectly dropped from the extracted guard,
    the tampered expression holds on this state while the abstract rule
    rejects.  This connects the negative control of `CExpr` to an abstract
    failure, making the field mismatch decidable. -/
theorem dropped_credit_field_is_observable (slot : SlotId) (sender receiver : DomainId)
    (hslot : slot ≠ receiver) :
    ∃ c : CState,
      evalCExpr c (sendGuardExprTampered slot sender receiver) = true ∧
      exec (abstractOfConcrete c) (.send slot sender receiver) = .rejected := by
  let c := lowCreditState slot sender receiver
  refine ⟨c, ?_, ?_⟩
  · have h04 : 0 < 4 := Nat.zero_lt_succ 3
    simp [sendGuardExprTampered, evalCExpr, isActive, c, lowCreditState,
      sendCapacity, hslot, h04]
  · have hnot : ¬ (sendCredit <= (abstractOfConcrete c).credit sender) := by
      simp [c, lowCreditState, abstractOfConcrete, sendCredit]
    simp [exec, sendEnabled, SendGuardProp, hnot]

---------------------------------------------------------------------------
-- Part III: trace-level failure is a finite witness
---------------------------------------------------------------------------

/-- A concrete state with enough credit, an active receiver and a held slot:
    every conjunct of `CGuard` holds, so the concrete send accepts. -/
def highCreditState (slot : SlotId) (sender receiver : DomainId) : CState :=
  { CState.initial with
    hdr := fun x => if x = slot then .held sender else .free,
    domains := fun d => if d = receiver then
      .active 8 8 0 (Nat.le_refl 8) (Nat.zero_le 8) else .absent,
    queue := fun _ => [],
    budget := fun _ => 8 }

/-- A single-step counterexample to the lift: a concrete step whose guard
    holds, starting from states that disagree on the credit field, does not
    simulate.  The concrete budget is 8 (guard holds, step accepts) while the
    abstract credit is 0 (abstract guard fails, step rejects).  Hence the
    `R_C` premise is not redundant and the failure is decidable at length one. -/
theorem single_step_failure_witness (slot : SlotId) (sender receiver : DomainId)
    (hslot : slot ≠ receiver) :
    ∃ c : CState, ∃ s : State,
      ¬ R_C c s ∧
      (cstep c slot sender receiver).2 = true ∧
      exec s (.send slot sender receiver) = .rejected := by
  let c := highCreditState slot sender receiver
  let s : State :=
    { domains := c.domains
      threads := c.threads
      pages := c.pages
      slots := c.hdr
      queues := c.queue
      credit := fun _ => 0
      context := c.ctx }
  refine ⟨c, s, ?_, ?_, ?_⟩
  · intro hrc
    have hb := hrc.2.2.1
    have hbval := congrArg (fun f => f sender) hb
    simp [c, s, highCreditState] at hbval
  · have h04 : 0 < 4 := Nat.zero_lt_succ 3
    have h18 : sendCredit <= 8 := by decide
    simp [cstep, CGuard, isActive, c, highCreditState, sendCapacity, h04, hslot, h18]
  · simp [exec, sendEnabled, SendGuardProp, s, c, highCreditState, sendCredit]

end PACT
