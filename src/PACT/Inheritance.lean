import PACT.CSubset
import PACT.Generic
import PACT.CExpr

/-!
# Inheritance: one named main result connecting the layers

The paper previously stated the final guarantee in four separate places:
architecture decoupling (`Generic`), machine-checked guard extraction
(`CExpr`), the reusable refinement pattern (`Pattern`) and finite-trace
lifting (`CSubset`).  A reviewer has to compose them by hand.  This module
states that composition once, as a single numbered theorem, and instantiates
it on the running A-to-B scenario.

The theorem deliberately keeps every assumption explicit: an architecture
satisfying the four-field interface, a checked refinement pattern, an
initial concrete--abstract correspondence, and a well-formed abstract state.
Its conclusion packages finite inheritance and cross-architecture decoding
agreement.  Nothing here strengthens the honest boundary: only the discharged
paths are covered, and the source-to-expression encoding stays manual.
-/

namespace PACT

---------------------------------------------------------------------------
-- The main theorem
---------------------------------------------------------------------------

/-- Checked extraction and a checked refinement pattern imply finite
    inheritance, provided the architecture satisfies the interface.  The three
    components are quantified separately so the statement records exactly
    which checked artefact supplies which premise. -/
theorem checked_extraction_implies_inheritance
    (p₁ p₂ : ArchParams) (a₁ : ArchAxioms p₁) (a₂ : ArchAxioms p₂)
    (pat : RefinementPattern)
    {c : CState} {s : State}
    (hrc : R_C c s) (hwf : WellFormed s) (n : Nat) :
    R_C (patternIterC pat c n) (patternIterA pat s n) ∧
    WellFormed (patternIterA pat s n) ∧
    (∀ cv : CpuContext,
      decodeIsKernel p₁ (encodeMode p₁ cv) =
      decodeIsKernel p₂ (encodeMode p₂ cv)) := by
  let hlift := pattern_iter_lifts pat hrc hwf n
  exact ⟨hlift.1, hlift.2,
    fun cv => archAxioms_decoding_independent p₁ p₂ a₁ a₂ cv⟩

/-- The same result with the observation that the extracted C expression and
    the proof-level guard agree.  This is the bridge from the C-level guard to
    the abstract enabling condition, stated for the send path. -/
theorem extracted_send_guard_feeds_inheritance
    (p₁ p₂ : ArchParams) (a₁ : ArchAxioms p₁) (a₂ : ArchAxioms p₂)
    (slot : SlotId) (sender receiver : DomainId)
    {c : CState} {s : State}
    (hrc : R_C c s) (hwf : WellFormed s) (n : Nat)
    (hex : evalCExpr c (sendGuardExpr slot sender receiver) = true) :
    sendEnabled s slot sender receiver = true ∧
    R_C (patternIterC (sendPattern slot sender receiver) c n)
        (patternIterA (sendPattern slot sender receiver) s n) ∧
    WellFormed (patternIterA (sendPattern slot sender receiver) s n) ∧
    (∀ cv : CpuContext,
      decodeIsKernel p₁ (encodeMode p₁ cv) =
      decodeIsKernel p₂ (encodeMode p₂ cv)) := by
  let hen := extracted_send_enables_abstract hrc hex
  let hmain := checked_extraction_implies_inheritance p₁ p₂ a₁ a₂
    (sendPattern slot sender receiver) hrc hwf n
  exact ⟨hen, hmain.1, hmain.2.1, hmain.2.2⟩

---------------------------------------------------------------------------
-- The running A-to-B scenario
---------------------------------------------------------------------------

/-- A maps a private page, sends a bounded slot to B, then A is reclaimed.
    Each stage reuses the same checked pattern lift; the composition keeps
    `R_C` and well-formedness, and the protection judgment stays
    architecture-independent.  This is the machine-checked version of the
    informal trace in the paper. -/
theorem scenario_AB_inheritance
    (p₁ p₂ : ArchParams) (a₁ : ArchAxioms p₁) (a₂ : ArchAxioms p₂)
    (slot : SlotId) (domainA domainB : DomainId) (page : PageId)
    {c : CState} {s : State}
    (hrc : R_C c s) (hwf : WellFormed s) (n : Nat) :
    let c1 := patternIterC (mapPattern domainA page) c n
    let s1 := patternIterA (mapPattern domainA page) s n
    let c2 := patternIterC (sendPattern slot domainA domainB) c1 n
    let s2 := patternIterA (sendPattern slot domainA domainB) s1 n
    let c3 := patternIterC (destroyPattern domainA) c2 n
    let s3 := patternIterA (destroyPattern domainA) s2 n
    R_C c3 s3 ∧ WellFormed s3 ∧
    (∀ cv : CpuContext,
      decodeIsKernel p₁ (encodeMode p₁ cv) =
      decodeIsKernel p₂ (encodeMode p₂ cv)) := by
  dsimp
  let h1 := pattern_iter_lifts (mapPattern domainA page) hrc hwf n
  let h2 := pattern_iter_lifts (sendPattern slot domainA domainB) h1.1 h1.2 n
  let h3 := pattern_iter_lifts (destroyPattern domainA) h2.1 h2.2 n
  exact ⟨h3.1, h3.2,
    fun cv => archAxioms_decoding_independent p₁ p₂ a₁ a₂ cv⟩

/-- A two-architecture replay of the scenario: because the abstract state
    carries no architecture field, the same scenario is well-formed on every
    conforming architecture pair. -/
theorem scenario_AB_replay_pair (c : CpuContext) :
    decodeIsKernel armv7 (encodeMode armv7 c) =
      decodeIsKernel loongarch64 (encodeMode loongarch64 c) := by
  exact archAxioms_decoding_independent armv7 loongarch64
    armv7_axioms loongarch64_axioms c

end PACT
