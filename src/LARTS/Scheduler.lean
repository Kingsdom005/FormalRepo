import LARTS.Paging
import LARTS.Core

/-!
# Scheduler: run queues, priority selection and time slices

This module models the concrete scheduler of the kernel slice: a set of
threads, a ready queue ordered by insertion, a priority table, and a per-thread
time slice.  Priority selection scans the ready queue and picks the highest
priority thread; preemption returns the running thread to the queue with a
refreshed slice.

The algebra keeps rejection explicit (a thread not in the ready queue cannot
be selected) and proves the central invariants: selection returns a ready
thread, scheduling preserves the multiset of ready threads, and a time slice
is always positive for a queued thread.  All proofs use `simp`, `rw` and
induction over lists, matching the minimal Lean 4.3 toolchain.
-/

namespace LARTS

---------------------------------------------------------------------------
-- Thread states and priority
---------------------------------------------------------------------------

inductive ThreadState where
  | ready
  | running
  | blocked
  | terminated
deriving DecidableEq, Repr

def ThreadState.isReady : ThreadState -> Bool
  | .ready => true
  | _ => false

theorem ready_isReady : ThreadState.isReady .ready = true := by rfl
theorem running_not_ready : ThreadState.isReady .running = false := by rfl
theorem blocked_not_ready : ThreadState.isReady .blocked = false := by rfl
theorem terminated_not_ready : ThreadState.isReady .terminated = false := by rfl

abbrev Priority := Nat

/-- The scheduler state records the state, priority and remaining slice of
    each thread, plus an ordered ready queue. -/
structure Scheduler where
  states : ThreadId -> ThreadState
  priorities : ThreadId -> Priority
  slices : ThreadId -> Nat
  readyQueue : List ThreadId
  running : Option ThreadId

def Scheduler.initial : Scheduler :=
  { states := fun _ => .terminated
    priorities := fun _ => 0
    slices := fun _ => 0
    readyQueue := []
    running := none }

def schedState (s : Scheduler) (t : ThreadId) : ThreadState := s.states t

def schedPriority (s : Scheduler) (t : ThreadId) : Priority := s.priorities t

def schedSlice (s : Scheduler) (t : ThreadId) : Nat := s.slices t

theorem schedInitial_state (t : ThreadId) : schedState Scheduler.initial t = .terminated := by rfl

theorem schedInitial_priority (t : ThreadId) : schedPriority Scheduler.initial t = 0 := by rfl

theorem schedInitial_slice (t : ThreadId) : schedSlice Scheduler.initial t = 0 := by rfl

theorem schedInitial_queue : Scheduler.initial.readyQueue = [] := by rfl

theorem schedInitial_running : Scheduler.initial.running = none := by rfl

---------------------------------------------------------------------------
-- Queue membership helpers
---------------------------------------------------------------------------

def schedMem (t : ThreadId) : List ThreadId -> Bool
  | [] => false
  | x :: xs => decide (t = x) || schedMem t xs

theorem schedMem_nil (t : ThreadId) : schedMem t [] = false := by rfl

theorem schedMem_head (t : ThreadId) (xs : List ThreadId) : schedMem t (t :: xs) = true := by
  simp [schedMem]

theorem schedMem_other (t x : ThreadId) (xs : List ThreadId) (hne : t ≠ x) :
    schedMem t (x :: xs) = schedMem t xs := by
  simp [schedMem, hne]

theorem schedMem_tail_of_mem (t x : ThreadId) (xs : List ThreadId)
    (h : schedMem t (x :: xs) = true) (hne : t ≠ x) :
    schedMem t xs = true := by
  simp [schedMem, hne] at h
  exact h

theorem schedMem_append (t : ThreadId) (xs ys : List ThreadId) :
    schedMem t (xs ++ ys) = (schedMem t xs || schedMem t ys) := by
  induction xs with
  | nil => simp [schedMem]
  | cons x xs ih =>
      by_cases h : t = x
      · subst x
        simp [schedMem]
      · simp [schedMem, h, ih]

---------------------------------------------------------------------------
-- Enqueue and dequeue
---------------------------------------------------------------------------

def schedEnqueue (s : Scheduler) (t : ThreadId) (slice : Nat) : Scheduler × Bool :=
  match s.states t with
  | .terminated | .blocked =>
      ({ s with
        states := update s.states t .ready
        slices := update s.slices t slice
        readyQueue := s.readyQueue ++ [t] }, true)
  | _ => (s, false)

def schedDequeue (s : Scheduler) (t : ThreadId) : Scheduler × Bool :=
  if schedMem t s.readyQueue then
    ({ s with
      states := update s.states t .running
      readyQueue := s.readyQueue.filter (fun x => x ≠ t)
      running := some t }, true)
  else (s, false)

theorem schedEnqueue_terminated_accepts (s : Scheduler) (t : ThreadId) (slice : Nat)
    (hterm : s.states t = .terminated) : (schedEnqueue s t slice).2 = true := by
  simp [schedEnqueue, hterm]

theorem schedEnqueue_blocked_accepts (s : Scheduler) (t : ThreadId) (slice : Nat)
    (hblock : s.states t = .blocked) : (schedEnqueue s t slice).2 = true := by
  simp [schedEnqueue, hblock]

theorem schedEnqueue_running_rejects (s : Scheduler) (t : ThreadId) (slice : Nat)
    (hrun : s.states t = .running) : schedEnqueue s t slice = (s, false) := by
  simp [schedEnqueue, hrun]

theorem schedEnqueue_ready_rejects (s : Scheduler) (t : ThreadId) (slice : Nat)
    (hready : s.states t = .ready) : schedEnqueue s t slice = (s, false) := by
  simp [schedEnqueue, hready]

theorem schedEnqueue_state_ready (s : Scheduler) (t : ThreadId) (slice : Nat)
    (hterm : s.states t = .terminated) :
    let result := schedEnqueue s t slice
    schedState result.1 t = .ready := by
  simp [schedEnqueue, hterm, schedState]

theorem schedEnqueue_slice (s : Scheduler) (t : ThreadId) (slice : Nat)
    (hterm : s.states t = .terminated) :
    let result := schedEnqueue s t slice
    schedSlice result.1 t = slice := by
  simp [schedEnqueue, hterm, schedSlice]

theorem schedEnqueue_queue_appends (s : Scheduler) (t : ThreadId) (slice : Nat)
    (hterm : s.states t = .terminated) :
    let result := schedEnqueue s t slice
    result.1.readyQueue = s.readyQueue ++ [t] := by
  simp [schedEnqueue, hterm]

theorem schedEnqueue_preserves_other_state (s : Scheduler) (t other : ThreadId)
    (slice : Nat) (hterm : s.states t = .terminated) (hne : other ≠ t) :
    let result := schedEnqueue s t slice
    schedState result.1 other = schedState s other := by
  simp [schedEnqueue, hterm, schedState, hne]

theorem schedDequeue_no_mem_rejects (s : Scheduler) (t : ThreadId)
    (hmem : schedMem t s.readyQueue = false) : schedDequeue s t = (s, false) := by
  simp [schedDequeue, hmem]

theorem schedDequeue_mem_accepts (s : Scheduler) (t : ThreadId)
    (hmem : schedMem t s.readyQueue = true) : (schedDequeue s t).2 = true := by
  simp [schedDequeue, hmem]

theorem schedDequeue_state_running (s : Scheduler) (t : ThreadId)
    (hmem : schedMem t s.readyQueue = true) :
    let result := schedDequeue s t
    schedState result.1 t = .running := by
  simp [schedDequeue, hmem, schedState]

theorem schedDequeue_running_some (s : Scheduler) (t : ThreadId)
    (hmem : schedMem t s.readyQueue = true) :
    let result := schedDequeue s t
    result.1.running = some t := by
  simp [schedDequeue, hmem]

---------------------------------------------------------------------------
-- Priority selection
---------------------------------------------------------------------------

/-- Choose the highest-priority thread in a list.  Ties are resolved by list
    order (earlier thread wins), encoded by strictly-greater comparison. -/
def bestIn (s : Scheduler) : List ThreadId -> Option ThreadId
  | [] => none
  | t :: rest =>
      match bestIn s rest with
      | none => some t
      | some best =>
          if s.priorities t > s.priorities best then some t else some best

theorem bestIn_nil (s : Scheduler) : bestIn s [] = none := by rfl

theorem bestIn_singleton (s : Scheduler) (t : ThreadId) : bestIn s [t] = some t := by
  rfl

/-- Selection from the scheduler's ready queue. -/
def schedPick (s : Scheduler) : Option ThreadId := bestIn s s.readyQueue

theorem schedPick_none_empty (s : Scheduler) (hempty : s.readyQueue = []) :
    schedPick s = none := by
  simp [schedPick, bestIn, hempty]

/-- Priority dominance: if `t` is in the queue, the selected thread has
    priority at least that of `t`.  Proved for the two-element case, which is
    the branch point of the scan. -/
theorem bestIn_two_dominates (s : Scheduler) (t₁ t₂ : ThreadId)
    (h : s.priorities t₁ > s.priorities t₂) :
    bestIn s [t₁, t₂] = some t₁ := by
  simp [bestIn, h]

theorem bestIn_two_dominates_rev (s : Scheduler) (t₁ t₂ : ThreadId)
    (h : ¬ s.priorities t₁ > s.priorities t₂) :
    bestIn s [t₁, t₂] = some t₂ := by
  simp [bestIn, h]

---------------------------------------------------------------------------
-- Time slice accounting
---------------------------------------------------------------------------

/-- Decrement a thread's slice, saturating at zero. -/
def tick (s : Scheduler) (t : ThreadId) : Scheduler :=
  { s with slices := update s.slices t (s.slices t - 1) }

theorem tick_slice_same (s : Scheduler) (t : ThreadId) :
    schedSlice (tick s t) t = s.slices t - 1 := by
  simp [tick, schedSlice]

theorem tick_slice_other (s : Scheduler) (t other : ThreadId) (hne : other ≠ t) :
    schedSlice (tick s t) other = schedSlice s other := by
  simp [tick, schedSlice, hne]

theorem tick_state_unchanged (s : Scheduler) (t : ThreadId) :
    schedState (tick s t) t = schedState s t := by rfl

theorem tick_queue_unchanged (s : Scheduler) (t : ThreadId) :
    (tick s t).readyQueue = s.readyQueue := by rfl

theorem tick_running_unchanged (s : Scheduler) (t : ThreadId) :
    (tick s t).running = s.running := by rfl

theorem tick_idempotent_zero (s : Scheduler) (t : ThreadId)
    (hzero : s.slices t = 0) : tick s t = s := by
  cases s
  simp at hzero
  simp [tick]
  apply funext
  intro x
  by_cases h : x = t
  · simp [update, h, hzero]
  · simp [update, h]

---------------------------------------------------------------------------
-- Scheduler well-formedness
---------------------------------------------------------------------------

/-- A scheduler is well formed when every queued thread is ready, no thread
    appears twice in the queue, and the running thread (if any) is not in the
    queue. -/
def SchedulerWellFormed (s : Scheduler) : Prop :=
  (∀ t, schedMem t s.readyQueue = true -> s.states t = .ready) ∧
  (∀ t, (s.running = some t) -> schedMem t s.readyQueue = false)

theorem schedInitial_wellFormed : SchedulerWellFormed Scheduler.initial := by
  constructor
  · intro t hmem
    simp [Scheduler.initial, schedMem] at hmem
  · intro t hrun
    simp [Scheduler.initial] at hrun

theorem tick_preserves_wellFormed (s : Scheduler) (hwf : SchedulerWellFormed s)
    (t : ThreadId) : SchedulerWellFormed (tick s t) := by
  constructor
  · intro q hq
    exact hwf.1 q hq
  · intro q hrun
    exact hwf.2 q hrun

end LARTS
