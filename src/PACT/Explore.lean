import PACT.MiniC

/-!
# Explore: bounded exhaustive differential audit

This module is *not* a proof.  It is an executable, bounded consistency check
that complements the universally quantified theorems in `MiniC` and `Safety`.

For a fixed finite action alphabet and a fixed initial concrete state, it
enumerates every action sequence up to a given length and checks, step by step:

  1. the accept/reject flag of the concrete slice equals the abstract flag;
  2. the abstract successor stays well formed on a finite probe domain;
  3. the field-by-field correspondence is preserved on that probe domain.

The theorems in `MiniC` prove these properties for *all* states and traces.
This audit re-checks them by computation on a bounded instance so that a
mistaken guard projection surfaces as a concrete counterexample.  It is a
differential test between the two executable definitions, not a new source of
soundness; its results are reported as experimental evidence only.
-/

namespace PACT

/-! A finite alphabet over two domains, three slots and two pages: small
    enough to enumerate, rich enough to exercise send, map and destroy with
    both accepted and rejected branches. -/

def auditAlphabet : List CAction :=
  [ CAction.send 10 1 2,
    CAction.send 11 1 2,
    CAction.send 12 2 1,
    CAction.map 1 7,
    CAction.map 1 8,
    CAction.destroy 1,
    CAction.destroy 2 ]

def auditInitial : CState :=
  let active : DomainState := .active 16 16 0 (Nat.le_refl 16) (Nat.zero_le 16)
  { CState.initial with
    domains := fun d => if d = 1 || d = 2 then active else .absent
    hdr := fun s => if s = 10 || s = 11 then .held 1 else .free
    budget := fun d => if d = 1 || d = 2 then 8 else 0 }

def auditAbstract : State :=
  { State.initial with
    domains := fun d =>
      if d = 1 || d = 2 then .active 16 16 0 (Nat.le_refl 16) (Nat.zero_le 16)
      else .absent
    slots := fun s => if s = 10 || s = 11 then .held 1 else .free
    credit := fun d => if d = 1 || d = 2 then 8 else 0 }

/-! Finite probe set.  Function equality in `R_C` is not decidable, so the
    audit checks equality on the ids that can appear in the alphabet and on
    two fresh ids with each step. -/

def probeIds : List Nat := [0, 1, 2, 7, 8, 10, 11, 12, 20, 21, 22]

def allOn (p : Nat -> Bool) : List Nat -> Bool
  | [] => true
  | x :: rest => p x && allOn p rest

/-! `DomainState` carries proof fields, so it has no decidable equality.  The
    audit compares its observable shape only: tag plus limit/reserved/used. -/

def domainStateEq (a b : DomainState) : Bool :=
  match a, b with
  | .absent, .absent => true
  | .dead, .dead => true
  | .active l₁ r₁ u₁ _ _, .active l₂ r₂ u₂ _ _ =>
      l₁ == l₂ && r₁ == r₂ && u₁ == u₂
  | _, _ => false

/-! Boolean projection of `R_C` on the probe domain. -/

def corrProbe (c : CState) (s : State) : Bool :=
  allOn (fun l => decide (c.hdr l == s.slots l)) probeIds &&
  allOn (fun q => decide ((c.queue q).length == (s.queues q).length)) probeIds &&
  allOn (fun d => decide (c.budget d == s.credit d)) probeIds &&
  allOn (fun p => decide (c.pages p == s.pages p)) probeIds &&
  allOn (fun t => decide (c.threads t == s.threads t)) probeIds &&
  allOn (fun d => domainStateEq (c.domains d) (s.domains d)) probeIds &&
  decide (c.ctx == s.context)

/-! Boolean projection of `WellFormed` on the probe domain. -/

def wfProbe (s : State) : Bool :=
  allOn (fun t => allOn (fun d =>
    match s.threads t with
    | some owner => decide (owner == d) == false || isActive (s.domains d)
    | none => true) probeIds) probeIds &&
  match s.context with
  | .kernel => true
  | .user t d => decide (s.threads t == some d) && isActive (s.domains d)

def flagC (c : CState) (a : CAction) : Bool := (stepC c a).2

def flagA (s : State) (a : CAction) : Bool := Outcome.acceptedFlag (stepA s a)

def nextA (s : State) (a : CAction) : State := Outcome.nextState s (stepA s a)

def stepAgreement (c : CState) (s : State) (a : CAction) : Bool :=
  corrProbe c s && wfProbe s &&
  (flagC c a == flagA s a) &&
  wfProbe (nextA s a) &&
  corrProbe (stepC c a).1 (nextA s a)

/-! Enumerate all action sequences of length exactly `n` without relying on
    list monad helpers unavailable in this Lean build. -/

def appendList : List CAction -> List CAction -> List CAction
  | xs, [] => xs
  | xs, y :: ys => appendList (xs ++ [y]) ys

def sequencesOver (alphabet : List CAction) : Nat -> List (List CAction)
  | 0 => [[]]
  | n + 1 =>
      let shorter := sequencesOver alphabet n
      let rec expand (ls : List (List CAction)) : List (List CAction) :=
        match ls with
        | [] => []
        | pre :: rest =>
            let rec withA (as : List CAction) : List (List CAction) :=
              match as with
              | [] => []
              | a :: more => appendList pre [a] :: withA more
            withA alphabet ++ expand rest
      expand shorter

def sequences (n : Nat) : List (List CAction) := sequencesOver auditAlphabet n

/-! Replay one trace, returning `false` at the first disagreement. -/

def replayAgreement (c : CState) (s : State) : List CAction -> Bool
  | [] => true
  | a :: rest =>
      if stepAgreement c s a then
        replayAgreement (stepC c a).1 (nextA s a) rest
      else false

def countOk : List Bool -> Nat
  | [] => 0
  | true :: rest => 1 + countOk rest
  | false :: rest => countOk rest

def auditAtDepthWith (alphabet : List CAction) (ci : CState) (sa : State)
    (n : Nat) : Nat × Nat :=
  let trs := sequencesOver alphabet n
  let results := trs.map (fun tr => replayAgreement ci sa tr)
  let good := countOk results
  (good, results.length - good)

def auditAtDepth (n : Nat) : Nat × Nat :=
  auditAtDepthWith auditAlphabet auditInitial auditAbstract n

/-! Exhaustive audit: depth 0--4 enumerate 1, 7, 49, 343 and 2401 traces;
    every step of every trace is checked against the abstract contract. -/

#eval auditAtDepth 0
#eval auditAtDepth 1
#eval auditAtDepth 2
#eval auditAtDepth 3
#eval auditAtDepth 4

/-! A second alphabet exercises the three newly discharged control paths:
    admission, bound-thread switch and syscall entry.  Depth 0--3 enumerates
    1, 6, 36 and 216 sequences.  A successful switch followed by syscall entry
    is reachable in this alphabet, so both branches of the context guard are
    audited, together with a destroy that invalidates a later switch. -/

def controlAlphabet : List CAction :=
  [ CAction.admit 3 8,
    CAction.admit 1 8,
    CAction.switch 20 1,
    CAction.switch 22 1,
    CAction.syscallEnter,
    CAction.destroy 2 ]

def controlInitial : CState :=
  let active : DomainState := .active 16 16 0 (Nat.le_refl 16) (Nat.zero_le 16)
  { CState.initial with
    domains := fun d => if d = 1 || d = 2 then active else .absent,
    threads := fun t => if t = 20 then some 1 else if t = 21 then some 2 else none }

def controlAbstract : State :=
  let active : DomainState := .active 16 16 0 (Nat.le_refl 16) (Nat.zero_le 16)
  { State.initial with
    domains := fun d => if d = 1 || d = 2 then active else .absent,
    threads := fun t => if t = 20 then some 1 else if t = 21 then some 2 else none }

#eval auditAtDepthWith controlAlphabet controlInitial controlAbstract 0
#eval auditAtDepthWith controlAlphabet controlInitial controlAbstract 1
#eval auditAtDepthWith controlAlphabet controlInitial controlAbstract 2
#eval auditAtDepthWith controlAlphabet controlInitial controlAbstract 3

/-! Negative control: a concrete state whose slot 10 is free while the abstract
    state still holds it by domain 1 must be rejected at step zero. -/

def auditBrokenInitial : CState :=
  { auditInitial with hdr := fun _ => .free }

#eval stepAgreement auditBrokenInitial auditAbstract (CAction.send 10 1 2)

/-! Second negative control: a switch into an unbound thread must disagree. -/

def controlBrokenInitial : CState :=
  { controlInitial with threads := fun _ => none }

#eval stepAgreement controlBrokenInitial controlAbstract (CAction.switch 20 1)

end PACT
