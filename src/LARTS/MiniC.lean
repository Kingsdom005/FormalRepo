import LARTS.Safety

/-!
# MiniC: a discharged refinement slice for bounded channel transfer

This module models a minimal C subset (`MiniC`) implementing one bounded
channel-transfer (BCT) path, `step_send`.  It is not a model of the whole
kernel; its only purpose is to discharge, for this single path, the simulation
obligation that the abstract model otherwise leaves conditional.

The concrete state records exactly the fields the abstract send rule reads or
writes.  The correspondence `R_C` is a decidable field-by-field projection with
no look-ahead condition.  Three lemmas are proved: a successful concrete step
simulates an abstract step, a rejected step has no successor on either side,
and finite MiniC traces lift to well-formed abstract traces.
-/

namespace LARTS

structure CState where
  hdr : SlotId -> SlotOwner
  queue : ChannelId -> List SlotId
  budget : DomainId -> Nat
  active : DomainId -> Bool
  ctx : CpuContext

def CState.initial : CState where
  hdr := fun _ => .free
  queue := fun _ => []
  budget := fun _ => 0
  active := fun _ => false
  ctx := .kernel

def CGuard (c : CState) (slot : SlotId) (sender receiver : DomainId) : Prop :=
  c.hdr slot = .held sender ∧
  c.active receiver = true ∧
  (c.queue receiver).length < sendCapacity ∧
  sendCredit <= c.budget sender

instance cguardDecidable (c : CState) (slot : SlotId) (sender receiver : DomainId) :
    Decidable (CGuard c slot sender receiver) := by
  unfold CGuard
  infer_instance

def cstep (c : CState) (slot : SlotId) (sender receiver : DomainId) : CState × Bool :=
  if CGuard c slot sender receiver then
    ({ c with
      hdr := update c.hdr slot (.inTransit sender receiver),
      queue := update c.queue receiver (c.queue receiver ++ [slot]),
      budget := update c.budget sender (c.budget sender - sendCredit) }, true)
  else
    (c, false)

def R_C (c : CState) (s : State) : Prop :=
  c.hdr = s.slots ∧
  c.queue = s.queues ∧
  c.budget = s.credit ∧
  (∀ d, c.active d = isActive (s.domains d)) ∧
  c.ctx = s.context

/-! --------------------------------------------------------------------------
   Lemma 1: successful concrete step simulates an abstract step
   -------------------------------------------------------------------------- -/

theorem csend_step_simulates {c c' : CState} {s : State}
    {slot : SlotId} {sender receiver : DomainId}
    (hrc : R_C c s)
    (hstep : cstep c slot sender receiver = (c', true)) :
    ∃ s', exec s (.send slot sender receiver) = .accepted s' ∧ R_C c' s' := by
  by_cases hg : CGuard c slot sender receiver
  · simp [cstep, hg] at hstep
    subst c'
    let ⟨hrHdr, hrQueue, hrBudget, hrActive, hrCtx⟩ := hrc
    have hslot : s.slots slot = .held sender := by
      rw [← hrHdr]
      exact hg.1
    have hactive : isActive (s.domains receiver) = true := by
      rw [← hrActive receiver]
      exact hg.2.1
    have hqueue : (s.queues receiver).length < sendCapacity := by
      rw [← hrQueue]
      exact hg.2.2.1
    have hcredit : sendCredit <= s.credit sender := by
      rw [← hrBudget]
      exact hg.2.2.2
    let s' : State := { s with
      slots := update s.slots slot (.inTransit sender receiver),
      queues := update s.queues receiver (s.queues receiver ++ [slot]),
      credit := update s.credit sender (s.credit sender - sendCredit) }
    refine ⟨s', ?_, ?_⟩
    · have hguard : sendEnabled s slot sender receiver = true := by
        simp [sendEnabled, SendGuardProp, hslot, hactive, hqueue, hcredit]
      simp [exec, hguard, s']
    · rw [hrHdr, hrQueue, hrBudget]
      simp [R_C, s', hrActive, hrCtx]
  · simp [cstep, hg] at hstep

/-! --------------------------------------------------------------------------
   Lemma 2: a rejected step has no successor on either side
   -------------------------------------------------------------------------- -/

theorem csend_reject_no_successor {c : CState} {s : State}
    {slot : SlotId} {sender receiver : DomainId}
    (hrc : R_C c s)
    (hstep : cstep c slot sender receiver = (c, false)) :
    exec s (.send slot sender receiver) = .rejected := by
  by_cases hg : CGuard c slot sender receiver
  · simp [cstep, hg] at hstep
  · simp [cstep, hg] at hstep
    let ⟨hrHdr, hrQueue, hrBudget, hrActive, _hrCtx⟩ := hrc
    have hnot : ¬ SendGuardProp s slot sender receiver := by
      intro hsg
      apply hg
      unfold CGuard
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrHdr]
        exact hsg.1
      · rw [hrActive receiver]
        exact hsg.2.1
      · rw [hrQueue]
        exact hsg.2.2.1
      · rw [hrBudget]
        exact hsg.2.2.2
    have hguard : sendEnabled s slot sender receiver = false := by
      simp [sendEnabled, hnot]
    simp [exec, hguard]

/-! --------------------------------------------------------------------------
   Lemma 3: finite MiniC traces lift to abstract traces
   -------------------------------------------------------------------------- -/

def CStep (c : CState) (slot : SlotId) (sender receiver : DomainId) : CState :=
  (cstep c slot sender receiver).1

def AStep (s : State) (slot : SlotId) (sender receiver : DomainId) : State :=
  (exec s (.send slot sender receiver)).nextState s

abbrev Trace := List (SlotId × DomainId × DomainId)

def runC (c : CState) : Trace -> CState
  | [] => c
  | (slot, sender, receiver) :: rest => runC (CStep c slot sender receiver) rest

def runA (s : State) : Trace -> State
  | [] => s
  | (slot, sender, receiver) :: rest => runA (AStep s slot sender receiver) rest

theorem csend_trace_lifts {c : CState} {s : State}
    (hrc : R_C c s) (hwf : WellFormed s) (tr : Trace) :
    R_C (runC c tr) (runA s tr) ∧ WellFormed (runA s tr) := by
  induction tr generalizing c s with
  | nil => exact ⟨hrc, hwf⟩
  | cons head rest ih =>
      let ⟨slot, sender, receiver⟩ := head
      by_cases hg : CGuard c slot sender receiver
      · have hstepC : cstep c slot sender receiver = (CStep c slot sender receiver, true) := by
          simp [cstep, CStep, hg]
        let ⟨s', hstepA, hrc'⟩ := csend_step_simulates hrc hstepC
        have hwf' : WellFormed s' := accepted_preserves_wellFormed hwf hstepA
        have hAS : AStep s slot sender receiver = s' := by
          simp [AStep, hstepA, Outcome.nextState]
        have hres := ih hrc' hwf'
        rw [← hAS] at hres
        exact hres
      · have hstepC : cstep c slot sender receiver = (c, false) := by
          simp [cstep, hg]
        have hstepA : exec s (.send slot sender receiver) = .rejected :=
          csend_reject_no_successor hrc hstepC
        have hCS : CStep c slot sender receiver = c := by
          simp [CStep, hstepC]
        have hAS : AStep s slot sender receiver = s := by
          simp [AStep, hstepA, Outcome.nextState]
        have hres := ih hrc hwf
        rw [← hCS, ← hAS] at hres
        exact hres

/-! --------------------------------------------------------------------------
   Executable trace replay (evidence for selected-trace consistency)
   -------------------------------------------------------------------------- -/

def mkPair (d sender receiver : DomainId) (l : SlotId) (cr : Nat) : CState × State :=
  let active : DomainState := .active 8 8 0 (Nat.le_refl 8) (Nat.zero_le 8)
  let s : State := { State.initial with
    domains := fun x => if x = d || x = sender || x = receiver then active else .absent,
    slots := fun x => if x = l then .held sender else .free,
    credit := fun x => if x = sender then cr else 0 }
  let c : CState := { CState.initial with
    hdr := fun x => if x = l then .held sender else .free,
    active := fun x => if x = d || x = sender || x = receiver then true else false,
    budget := fun x => if x = sender then cr else 0 }
  (c, s)

/-! Flag sequence produced by replaying a trace on the concrete machine. -/
def replayFlags (c : CState) : Trace -> List Bool
  | [] => []
  | (slot, sender, receiver) :: rest =>
      (cstep c slot sender receiver).2 ::
        replayFlags (CStep c slot sender receiver) rest

/-! A matched initial pair with several sender-held slots for one receiver, so
   that a multi-step trace can exercise success, capacity rejection and the
   no-double-send case. -/
def mkScenario (sender receiver : DomainId) (slots : List SlotId) (cr cap : Nat) :
    CState × State :=
  let active : DomainState := .active cap cap 0 (Nat.le_refl cap) (Nat.zero_le cap)
  let held : SlotId -> SlotOwner :=
    fun x => if slots.contains x then .held sender else .free
  let s : State := { State.initial with
    domains := fun x => if x = sender || x = receiver then active else .absent,
    slots := held,
    credit := fun x => if x = sender then cr else 0 }
  let c : CState := { CState.initial with
    hdr := held,
    active := fun x => x = sender || x = receiver,
    budget := fun x => if x = sender then cr else 0 }
  (c, s)

/-! Trace 1: four successful sends filling the queue, then a fifth that is
   rejected because the channel is full.  Trace 2 repeats a send of an
   already-transferred slot, which is rejected on ownership grounds. -/
#eval let (c, _s) := mkScenario 1 2 [10, 11, 12, 13, 14] 8 4
      replayFlags c [(10,1,2), (11,1,2), (12,1,2), (13,1,2), (14,1,2)]

#eval let (c, _s) := mkScenario 1 2 [10] 8 4
      replayFlags c [(10,1,2), (10,1,2)]

#eval let (c, _s) := mkScenario 1 2 [10, 11] 1 4
      replayFlags c [(10,1,2), (11,1,2)]

end LARTS
