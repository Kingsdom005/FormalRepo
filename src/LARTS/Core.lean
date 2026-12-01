import Lean

/-!
# LARTS UEM: typed state space

This module represents the three protection boundaries used in the thesis:
execution domains, private pages, and deterministic communication slots.
Several local invariants are made unrepresentable by algebraic data types:

* a budget always satisfies `used <= reserved <= limit`;
* a page has exactly one ownership constructor;
* a channel slot has exactly one ownership constructor;
* a dead domain carries no budget object.

Cross-component invariants are stated in `LARTS.Safety` and proved preserved
by the executable transition function.
-/

namespace LARTS

abbrev DomainId := Nat
abbrev ThreadId := Nat
abbrev PageId := Nat
abbrev SlotId := Nat
abbrev ChannelId := Nat

inductive DomainState where
  | absent
  | active (limit reserved used : Nat)
      (reserved_le_limit : reserved <= limit)
      (used_le_reserved : used <= reserved)
  | dead

inductive PageOwner where
  | free
  | kernel
  | privatePage (domain : DomainId)
  | sharedPage (members : List DomainId)
deriving DecidableEq, Repr

inductive SlotOwner where
  | free
  | held (domain : DomainId)
  | inTransit (sender receiver : DomainId)
deriving DecidableEq, Repr

inductive CpuContext where
  | kernel
  | user (thread : ThreadId) (domain : DomainId)
deriving DecidableEq, Repr

structure State where
  domains : DomainId -> DomainState
  threads : ThreadId -> Option DomainId
  pages : PageId -> PageOwner
  slots : SlotId -> SlotOwner
  queues : ChannelId -> List SlotId
  credit : DomainId -> Nat
  context : CpuContext

def State.initial : State where
  domains := fun _ => .absent
  threads := fun _ => none
  pages := fun _ => .free
  slots := fun _ => .free
  queues := fun _ => []
  credit := fun _ => 0
  context := .kernel

/-! The channel queue is indexed by the receiving domain, so `ChannelId` and
`DomainId` share the same representation in this slice.  `credit` is the
per-domain transfer budget consumed by a successful send; it is the abstract
counterpart of the concrete `kappa.budget` field and is independent of the
allocation budget stored inside `DomainState`. -/

def update [DecidableEq alpha] (f : alpha -> beta) (key : alpha) (value : beta) :
    alpha -> beta :=
  fun candidate => if candidate = key then value else f candidate

@[simp] theorem update_same [DecidableEq alpha] (f : alpha -> beta) (key : alpha)
    (value : beta) :
    update f key value key = value := by
  simp [update]

@[simp] theorem update_other [DecidableEq alpha] (f : alpha -> beta) (key other : alpha)
    (value : beta) (hne : other ≠ key) :
    update f key value other = f other := by
  simp [update, hne]

def domainActive (s : State) (domain : DomainId) : Prop :=
  exists limit reserved used hrl hur,
    s.domains domain = .active limit reserved used hrl hur

def pageBelongsTo (owner : PageOwner) (domain : DomainId) : Prop :=
  match owner with
  | .privatePage ownerDomain => ownerDomain = domain
  | .sharedPage members => members.contains domain = true
  | .free | .kernel => False

def slotMentions (owner : SlotOwner) (domain : DomainId) : Prop :=
  match owner with
  | .held ownerDomain => ownerDomain = domain
  | .inTransit sender receiver => sender = domain \/ receiver = domain
  | .free => False

def canUserAccess (s : State) (domain : DomainId) (page : PageId) : Bool :=
  match s.pages page with
  | .privatePage owner => decide (owner = domain)
  | .sharedPage members => members.contains domain
  | .free | .kernel => false

theorem private_page_isolation {s : State} {owner intruder : DomainId} {page : PageId}
    (howner : s.pages page = .privatePage owner) (hne : intruder ≠ owner) :
    canUserAccess s intruder page = false := by
  have hreverse : owner ≠ intruder := Ne.symm hne
  simp [canUserAccess, howner, hreverse]

theorem kernel_page_inaccessible {s : State} {domain : DomainId} {page : PageId}
    (howner : s.pages page = .kernel) :
    canUserAccess s domain page = false := by
  simp [canUserAccess, howner]

theorem budget_bounds_of_active {s : State} {domain limit reserved used : Nat}
    {hrl : reserved <= limit} {hur : used <= reserved}
    (_hactive : s.domains domain = .active limit reserved used hrl hur) :
    used <= reserved /\ reserved <= limit := by
  exact And.intro hur hrl

end LARTS
