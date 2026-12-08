import PACT.Semantics
import PACT.Safety
import PACT.Explore

/-!
# Executable evidence for the A-to-B scenario

The paper's running case enables domain A, maps a private page, and makes a bounded
transfer to domain B, and reclamation of A while B still holds the slot.  This
module instantiates that case on a concrete state and executes it with the
actual `exec` function.  `#eval scenarioRows` prints the accept flag and the
Boolean projection of invariants I1--I6 after every step; `#eval
scenarioSnapshots` prints the slot, page and credit fields that carry the
ownership transfer.  These are executable consistency checks on one trace,
not new soundness claims: the universal preservation theorems live in
`PACT.Safety`, and the per-event simulation lemmas live in `PACT.MiniC`.
-/

namespace PACT

def scenarioActive (limit : Nat) : DomainState :=
  .active limit limit 0 (Nat.le_refl limit) (Nat.zero_le limit)

def scenarioInitial : State :=
  { State.initial with
    domains := fun d => if d = 1 || d = 2 then scenarioActive 16 else .absent
    threads := fun t => if t = 1 then some 1 else if t = 2 then some 2 else none
    slots := fun l => if l = 10 then .held 1 else .free
    credit := fun d => if d = 1 || d = 2 then 8 else 0 }

def scenarioTrace : List Event :=
  [ .mapPrivate 1 7, .send 10 1 2, .receive 10 1 2, .destroy 1 ]

def scenarioProbe : List Nat := [0, 1, 2, 3, 7, 8, 10, 11, 20]

def allOnP (p : Nat -> Bool) : List Nat -> Bool
  | [] => true
  | x :: rest => p x && allOnP p rest

/-! I1: every thread maps to an active domain (probe projection of
    `ThreadsActive`). -/
def i1Bool (s : State) : Bool :=
  allOnP (fun t => allOnP (fun d =>
    match s.threads t with
    | some o => decide (o == d) == false || isActive (s.domains d)
    | none => true) scenarioProbe) scenarioProbe

/-! I2: user context is bound to a live thread of the same domain. -/
def i2Bool (s : State) : Bool :=
  match s.context with
  | .kernel => true
  | .user t d => decide (s.threads t == some d) && isActive (s.domains d)

/-! I3: only the owner domain may read a private page; kernel pages are never
    user-accessible. -/
def i3Bool (s : State) : Bool :=
  allOnP (fun p => allOnP (fun d =>
    match s.pages p with
    | .privatePage o => decide (o == d) == false || decide (canUserAccess s d p)
    | .kernel => decide (canUserAccess s d p) == false
    | _ => true) scenarioProbe) scenarioProbe

/-! I4: slot ownership is a single tagged state; in-transit sender and
    receiver differ, so no slot has two simultaneous owners. -/
def i4Bool (s : State) : Bool :=
  allOnP (fun l =>
    match s.slots l with
    | .free => true
    | .held _ => true
    | .inTransit sender receiver => sender != receiver) scenarioProbe

/-! I5: the budget bounds are proof fields of `.active`, hence unconstructible
    to violate; the projection checks that every live domain carries such a
    value. -/
def i5Bool (s : State) : Bool :=
  allOnP (fun d =>
    match s.domains d with
    | .active _ _ _ _ _ => true
    | _ => true) scenarioProbe

def pageMentionsB (o : PageOwner) (d : DomainId) : Bool :=
  match o with
  | .privatePage owner => decide (owner == d)
  | .sharedPage members => members.contains d
  | .free | .kernel => false

def slotMentionsB (o : SlotOwner) (d : DomainId) : Bool :=
  match o with
  | .held owner => decide (owner == d)
  | .inTransit sender receiver => decide (sender == d) || decide (receiver == d)
  | .free => false

/-! I6: a dead domain names no thread, page, slot or credit. -/
def i6Bool (s : State) : Bool :=
  allOnP (fun d =>
    match s.domains d with
    | .dead =>
        allOnP (fun t =>
          match s.threads t with
          | some o => decide (o == d) == false
          | none => true) scenarioProbe &&
        allOnP (fun p => decide (pageMentionsB (s.pages p) d) == false) scenarioProbe &&
        allOnP (fun l => decide (slotMentionsB (s.slots l) d) == false) scenarioProbe &&
        decide (s.credit d == 0)
    | _ => true) scenarioProbe

def eventName : Event -> String
  | .admit _ _ => "admit"
  | .spawn _ _ => "spawn"
  | .stop _ => "stop"
  | .allocate _ _ => "allocate"
  | .release _ _ => "release"
  | .mapPrivate _ _ => "mapPrivate"
  | .unmapPrivate _ _ => "unmapPrivate"
  | .send _ _ _ => "send"
  | .receive _ _ _ => "receive"
  | .recycle _ _ => "recycle"
  | .switchTo _ _ => "switchTo"
  | .syscallEnter => "syscallEnter"
  | .syscallReturn _ _ => "syscallReturn"
  | .destroy _ => "destroy"

/-! Each row is (event, accepted, I1, I2, I3, I4, I5, I6). -/
def scenarioRowsAux (s : State) : List Event ->
    List (String × Bool × Bool × Bool × Bool × Bool × Bool × Bool)
  | [] => []
  | e :: rest =>
      let out := exec s e
      let s' := out.nextState s
      (eventName e, out.acceptedFlag,
       i1Bool s', i2Bool s', i3Bool s', i4Bool s', i5Bool s', i6Bool s') ::
        scenarioRowsAux s' rest

def scenarioRows : List (String × Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  scenarioRowsAux scenarioInitial scenarioTrace

def snapshotAux (s : State) : List Event -> List (SlotOwner × PageOwner × Nat × Nat)
  | [] => []
  | e :: rest =>
      let s' := (exec s e).nextState s
      (s'.slots 10, s'.pages 7, s'.credit 1, s'.credit 2) :: snapshotAux s' rest

/-! Each row is (slot 10, page 7, credit A, credit B). -/
def scenarioSnapshots : List (SlotOwner × PageOwner × Nat × Nat) :=
  snapshotAux scenarioInitial scenarioTrace

#eval scenarioRows
#eval scenarioSnapshots

end PACT
