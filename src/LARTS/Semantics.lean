import LARTS.Core

/-!
# Executable small-step semantics

Rejected events are observationally explicit and leave the state unchanged.
Accepted events perform one atomic UEM transition.  This matches the thesis
boundary: the model specifies protection-relevant kernel effects rather than
individual instructions.
-/

namespace LARTS

inductive Event where
  | admit (domain : DomainId) (limit : Nat)
  | spawn (domain : DomainId) (thread : ThreadId)
  | stop (thread : ThreadId)
  | allocate (domain : DomainId) (amount : Nat)
  | release (domain : DomainId) (amount : Nat)
  | mapPrivate (domain : DomainId) (page : PageId)
  | unmapPrivate (domain : DomainId) (page : PageId)
  | send (slot : SlotId) (sender receiver : DomainId)
  | receive (slot : SlotId) (sender receiver : DomainId)
  | recycle (slot : SlotId) (domain : DomainId)
  | switchTo (thread : ThreadId) (domain : DomainId)
  | syscallEnter
  | syscallReturn (thread : ThreadId) (domain : DomainId)
  | destroy (domain : DomainId)
deriving Repr

inductive Outcome where
  | accepted (state : State)
  | rejected

def Outcome.nextState (prior : State) : Outcome -> State
  | .accepted state => state
  | .rejected => prior

def Outcome.acceptedFlag : Outcome -> Bool
  | .accepted _ => true
  | .rejected => false

def isActive : DomainState -> Bool
  | .active _ _ _ _ _ => true
  | .absent | .dead => false

def clearDomainPage (domain : DomainId) (owner : PageOwner) : PageOwner :=
  match owner with
  | .privatePage ownerDomain =>
      if ownerDomain = domain then .free else owner
  | .sharedPage members =>
      if members.contains domain then .free else owner
  | .free | .kernel => owner

def clearDomainSlot (domain : DomainId) (owner : SlotOwner) : SlotOwner :=
  match owner with
  | .held ownerDomain =>
      if ownerDomain = domain then .free else owner
  | .inTransit sender receiver =>
      if sender = domain || receiver = domain then .free else owner
  | .free => .free

def clearDomainThread (threads : ThreadId -> Option DomainId) (domain : DomainId) :
    ThreadId -> Option DomainId :=
  fun thread => if threads thread = some domain then none else threads thread

def clearDomainContext (context : CpuContext) (domain : DomainId) : CpuContext :=
  match context with
  | .user _ activeDomain => if activeDomain = domain then .kernel else context
  | .kernel => .kernel

def exec (s : State) : Event -> Outcome
  | .admit domain limit =>
      match s.domains domain with
      | .absent =>
          let active : DomainState :=
            .active limit limit 0 (Nat.le_refl limit) (Nat.zero_le limit)
          .accepted { s with domains := update s.domains domain active }
      | _ => .rejected
  | .spawn domain thread =>
      if isActive (s.domains domain) && decide (s.threads thread = none) then
        .accepted { s with threads := update s.threads thread (some domain) }
      else .rejected
  | .stop thread =>
      match s.threads thread with
      | none => .rejected
      | some _ =>
          let context := match s.context with
            | .user running _ => if running = thread then .kernel else s.context
            | .kernel => .kernel
          .accepted { s with threads := update s.threads thread none, context := context }
  | .allocate domain amount =>
      match s.domains domain with
      | .active limit reserved used hrl _ =>
          if hcap : used + amount <= reserved then
            let active : DomainState := .active limit reserved (used + amount) hrl hcap
            .accepted { s with domains := update s.domains domain active }
          else .rejected
      | _ => .rejected
  | .release domain amount =>
      match s.domains domain with
      | .active limit reserved used hrl hur =>
          if amount <= used then
            let active : DomainState := .active limit reserved (used - amount) hrl
              (Nat.le_trans (Nat.sub_le used amount) hur)
            .accepted { s with domains := update s.domains domain active }
          else .rejected
      | _ => .rejected
  | .mapPrivate domain page =>
      if isActive (s.domains domain) && decide (s.pages page = .free) then
        .accepted { s with pages := update s.pages page (.privatePage domain) }
      else .rejected
  | .unmapPrivate domain page =>
      if s.pages page = .privatePage domain then
        .accepted { s with pages := update s.pages page .free }
      else .rejected
  | .send slot sender receiver =>
      if s.slots slot = .held sender && isActive (s.domains receiver) then
        .accepted { s with slots := update s.slots slot (.inTransit sender receiver) }
      else .rejected
  | .receive slot sender receiver =>
      if s.slots slot = .inTransit sender receiver then
        .accepted { s with slots := update s.slots slot (.held receiver) }
      else .rejected
  | .recycle slot domain =>
      if s.slots slot = .held domain then
        .accepted { s with slots := update s.slots slot .free }
      else .rejected
  | .switchTo thread domain =>
      if s.threads thread = some domain && isActive (s.domains domain) then
        .accepted { s with context := .user thread domain }
      else .rejected
  | .syscallEnter =>
      match s.context with
      | .user _ _ => .accepted { s with context := .kernel }
      | .kernel => .rejected
  | .syscallReturn thread domain =>
      if s.threads thread = some domain && isActive (s.domains domain) then
        .accepted { s with context := .user thread domain }
      else .rejected
  | .destroy domain =>
      .accepted {
        domains := update s.domains domain .dead
        threads := clearDomainThread s.threads domain
        pages := fun page => clearDomainPage domain (s.pages page)
        slots := fun slot => clearDomainSlot domain (s.slots slot)
        context := clearDomainContext s.context domain
      }

theorem rejected_is_noop {s : State} {event : Event}
    (hreject : exec s event = .rejected) :
    (exec s event).nextState s = s := by
  rw [hreject]
  rfl

def run : State -> List Event -> State
  | state, [] => state
  | state, event :: rest => run ((exec state event).nextState state) rest

end LARTS
