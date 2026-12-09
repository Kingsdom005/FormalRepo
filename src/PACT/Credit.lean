import PACT.Semantics

/-!
# Credit accounting: machine-checked monotonicity

The paper states that transfer credit is a one-way sender budget: a successful
send debits it, receive does not credit the receiver, and destruction zeroes it.
This module turns that prose into checked theorems over the executable rules.
The key statement is `credit_never_increases_trace`: along *any* finite event
sequence, no domain's credit exceeds its initial value, independent of which
guards fired.  This is the conservation side of invariant I5 and closes the
semantic gap left by a purely textual account of receive.
-/

namespace PACT

/-- Exact debit of a successful send: the sender loses `sendCredit`, not an
    unspecified positive amount. -/
theorem send_debits_exactly (s : State) (slot : SlotId) (sender receiver : DomainId)
    (hacc : (exec s (.send slot sender receiver)).acceptedFlag = true) :
    ((exec s (.send slot sender receiver)).nextState s).credit sender =
      s.credit sender - sendCredit := by
  unfold Outcome.acceptedFlag at hacc
  by_cases hg : sendEnabled s slot sender receiver
  · simp [exec, hg, Outcome.nextState]
  · simp [exec, hg] at hacc

/-- A successful send leaves every other domain's credit unchanged. -/
theorem send_preserves_other_credit (s : State) (slot : SlotId)
    (sender receiver other : DomainId) (hneq : other ≠ sender) :
    ((exec s (.send slot sender receiver)).nextState s).credit other =
      s.credit other := by
  by_cases hg : sendEnabled s slot sender receiver <;>
    simp [exec, hg, Outcome.nextState, hneq]

/-- Reception is credit-neutral: it only flips slot ownership. -/
theorem receive_credit_neutral (s : State) (slot : SlotId)
    (sender receiver : DomainId) :
    ((exec s (.receive slot sender receiver)).nextState s).credit = s.credit := by
  by_cases hg : s.slots slot = .inTransit sender receiver <;>
    simp [exec, hg, Outcome.nextState]

/-- Every single step, accepted or rejected, is non-increasing in credit. -/
theorem credit_never_increases_step (s : State) (event : Event) (d : DomainId) :
    ((exec s event).nextState s).credit d ≤ s.credit d := by
  cases event with
  | admit domain _ =>
      cases h : s.domains domain <;> simp [exec, h, Outcome.nextState]
  | spawn domain thread =>
      by_cases h : isActive (s.domains domain) && decide (s.threads thread = none) <;>
        simp [exec, h, Outcome.nextState]
  | stop thread =>
      cases h : s.threads thread <;> simp [exec, h, Outcome.nextState]
  | allocate domain amount =>
      cases hdom : s.domains domain with
      | active limit reserved used hrl hur =>
          by_cases hcap : used + amount ≤ reserved <;>
            simp [exec, hdom, hcap, Outcome.nextState]
      | absent => simp [exec, hdom, Outcome.nextState]
      | dead => simp [exec, hdom, Outcome.nextState]
  | release domain amount =>
      cases hdom : s.domains domain with
      | active limit reserved used hrl hur =>
          by_cases hcap : amount ≤ used <;>
            simp [exec, hdom, hcap, Outcome.nextState]
      | absent => simp [exec, hdom, Outcome.nextState]
      | dead => simp [exec, hdom, Outcome.nextState]
  | mapPrivate domain page =>
      by_cases h : isActive (s.domains domain) && decide (s.pages page = .free) <;>
        simp [exec, h, Outcome.nextState]
  | unmapPrivate domain page =>
      by_cases h : s.pages page = .privatePage domain <;> simp [exec, h, Outcome.nextState]
  | send slot sender receiver =>
      by_cases h : sendEnabled s slot sender receiver
      · simp [exec, h, Outcome.nextState]
        by_cases hd : d = sender
        · simp [update, hd]
          exact Nat.sub_le _ _
        · simp [update, hd]
      · simp [exec, h, Outcome.nextState]
  | receive slot sender receiver =>
      by_cases h : s.slots slot = .inTransit sender receiver <;> simp [exec, h, Outcome.nextState]
  | recycle slot domain =>
      by_cases h : s.slots slot = .held domain <;> simp [exec, h, Outcome.nextState]
  | switchTo thread domain =>
      by_cases h : s.threads thread = some domain && isActive (s.domains domain) <;>
        simp [exec, h, Outcome.nextState]
  | syscallEnter =>
      cases h : s.context <;> simp [exec, h, Outcome.nextState]
  | syscallReturn thread domain =>
      by_cases h : s.threads thread = some domain && isActive (s.domains domain) <;>
        simp [exec, h, Outcome.nextState]
  | destroy domain =>
      simp [exec, Outcome.nextState]
      by_cases h : d = domain <;> simp [update, h]

/-- Destruction clears the destroyed domain's transfer budget. -/
theorem destroy_zeroes_credit (s : State) (d : DomainId) :
    ((exec s (.destroy d)).nextState s).credit d = 0 := by
  simp [exec, Outcome.nextState]

/-- Trace-level credit monotonicity, proved by induction on the event list. -/
theorem credit_never_increases_trace (s : State) (tr : List Event) (d : DomainId) :
    (run s tr).credit d ≤ s.credit d := by
  induction tr generalizing s with
  | nil => exact Nat.le_refl _
  | cons event rest ih =>
      exact Nat.le_trans (ih ((exec s event).nextState s))
        (credit_never_increases_step s event d)

end PACT
