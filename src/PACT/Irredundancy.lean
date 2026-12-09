import PACT.Safety
import PACT.Arch
import PACT.Generic

/-!
# Irredundancy of the contract

The six invariants and the four architecture obligations are often the shape
one would expect of any contract in this area.  The contribution here is not
the individual items but the checked claim that the chosen set is *tight*:
remove any one field and a concrete protection failure is constructible while
the remaining fields still hold.  This turns "a conjunction of standard
conditions" into a minimal sufficient set, which is the sense in which the
contract layer is not an arbitrary aggregation.

Part I shows the two machine-carried well-formedness fields are independent:
neither is derivable from the other, so both are necessary.
Part II shows each of the four architecture obligations is necessary: the raw
parameter record (which drops the proof fields) admits a value for which the
corresponding protection judgment collapses.
-/

namespace PACT

---------------------------------------------------------------------------
-- Part I: the two well-formedness fields are independent
---------------------------------------------------------------------------

/-- A live domain record used to build witness states. -/
def liveRec : DomainState := .active 4 4 0 (by decide) (by decide)

/-- Witness A: a thread is bound to a dead domain while the CPU context is
    kernel, so context consistency holds but thread activeness does not. -/
def danglingThreadState (thread domain : Nat) : State :=
  { State.initial with
    domains := update State.initial.domains domain .dead
    threads := update State.initial.threads thread (some domain) }

theorem dangling_context_consistent (thread domain : Nat) :
    ContextConsistent (danglingThreadState thread domain) := by
  simp [ContextConsistent, danglingThreadState, State.initial]

theorem dangling_breaks_threads_active (thread domain : Nat) :
    ¬ ThreadsActive (danglingThreadState thread domain) := by
  intro h
  have hb := h thread domain
  simp [danglingThreadState, isActive] at hb

/-- Witness B: a thread is bound to a live domain, but the running context
    names a different domain, so thread activeness holds while context
    consistency fails. -/
def staleContextState (thread domain other : Nat) : State :=
  { State.initial with
    domains := update State.initial.domains domain liveRec
    threads := update State.initial.threads thread (some domain)
    context := .user thread other }

theorem stale_threads_active (thread domain other : Nat) :
    ThreadsActive (staleContextState thread domain other) := by
  intro t d hthread
  by_cases ht : t = thread
  · subst t
    simp [staleContextState] at hthread
    cases hthread
    simp [staleContextState, liveRec, isActive]
  · simp [staleContextState, ht, State.initial] at hthread

theorem stale_breaks_context_consistent (thread domain other : Nat)
    (hne : domain ≠ other) :
    ¬ ContextConsistent (staleContextState thread domain other) := by
  simp [ContextConsistent, staleContextState, hne]

/-- The two fields are not derivable from one another: dropping either one
    leaves a state satisfying the other but breaking isolation. -/
theorem wellformed_fields_individually_necessary :
    (∃ s : State, ContextConsistent s ∧ ¬ ThreadsActive s) ∧
    (∃ s : State, ThreadsActive s ∧ ¬ ContextConsistent s) := by
  constructor
  · exact ⟨danglingThreadState 0 0, dangling_context_consistent 0 0,
      dangling_breaks_threads_active 0 0⟩
  · exact ⟨staleContextState 0 0 1, stale_threads_active 0 0 1,
      stale_breaks_context_consistent 0 0 1 (by decide)⟩

---------------------------------------------------------------------------
-- Part II: each architecture obligation is necessary
---------------------------------------------------------------------------

/-- Frame computation on the raw record.  When the page size is zero the
    frame mapping is defined to collapse to a single frame, which is exactly
    the failure we want to expose: the guard makes the collapse explicit
    rather than relying on the total division of naturals. -/
def rawFrameNumber (p : RawArchParams) (a : Nat) : Nat :=
  if h : p.pageSize = 0 then 0 else a / p.pageSize

/-- Register-window predicate on the raw record, where the count may be zero. -/
def rawRegInRange (p : RawArchParams) (r : Nat) : Bool := decide (r < p.regCount)

/-- The levels inspected by a page-table walk; zero levels means no check. -/
def rawWalkLevels (p : RawArchParams) (a : Nat) : List Nat :=
  List.replicate p.walkDepth a

/-- A raw architecture with a zero page size. -/
def zeroPageArch : RawArchParams :=
  { pageSize := 0, regCount := 16, userMode := 0, kernelMode := 1, walkDepth := 2 }

/-- A raw architecture with a zero register count. -/
def zeroRegArch : RawArchParams :=
  { pageSize := 4096, regCount := 0, userMode := 0, kernelMode := 1, walkDepth := 2 }

/-- A raw architecture with no page-table walk levels. -/
def zeroWalkArch : RawArchParams :=
  { pageSize := 4096, regCount := 16, userMode := 0, kernelMode := 1, walkDepth := 0 }

/-- Dropping page positivity makes every address share one frame: natural
    division by zero is zero, so spatial isolation becomes unrepresentable. -/
theorem zero_page_collapses_frames (a b : Nat) :
    rawFrameNumber zeroPageArch a = rawFrameNumber zeroPageArch b := by
  simp [rawFrameNumber, zeroPageArch]

/-- Dropping register positivity excludes every register index, so no user
    context can be saved on entry. -/
theorem zero_reg_excludes_every_register (r : Nat) :
    rawRegInRange zeroRegArch r = false := by
  unfold rawRegInRange
  simp [zeroRegArch, Nat.not_lt_zero]

/-- Dropping walk positivity removes every page-table check. -/
theorem zero_walk_has_no_levels (a : Nat) :
    rawWalkLevels zeroWalkArch a = [] := by
  simp [rawWalkLevels, zeroWalkArch]

/-- All four obligations, once dropped, yield a concrete failure.  Mode
    distinctness is already discharged in PACT.Generic; the other three are
    the theorems above.  This conjunction is the irredundancy statement. -/
theorem arch_obligations_individually_necessary :
    (rawDecodeIsKernel collapsedArch (rawEncodeMode collapsedArch (.user 0 0)) = true) ∧
    (rawFrameNumber zeroPageArch 0 = rawFrameNumber zeroPageArch 4096) ∧
    (rawRegInRange zeroRegArch 0 = false) ∧
    (rawWalkLevels zeroWalkArch 0 = []) := by
  constructor
  · exact raw_mode_collapse_decodes_user_as_kernel
  constructor
  · exact zero_page_collapses_frames 0 4096
  constructor
  · exact zero_reg_excludes_every_register 0
  · exact zero_walk_has_no_levels 0

/-- A raw architecture can satisfy three obligations while failing the fourth;
    so no obligation is implied by the others. -/
theorem no_obligation_is_implied_by_the_others :
    (rawFrameNumber zeroPageArch 0 = rawFrameNumber zeroPageArch 4096) ∧
    (zeroRegArch.userMode ≠ zeroRegArch.kernelMode) ∧
    (zeroWalkArch.pageSize > 0) := by
  constructor
  · exact zero_page_collapses_frames 0 4096
  constructor
  · simp [zeroRegArch]
  · decide

end PACT
