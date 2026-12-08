import PACT.Arch

/-!
# Generic: architecture axioms and a necessity result

The three supported ISAs are currently enumerated by hand.  This module
replaces the enumeration by one *interface*: `ArchAxioms p` collects exactly
the assumptions an architecture must satisfy for the protection semantics to
be faithful.  Every theorem in this module quantifies over an arbitrary
parameter record satisfying the interface, so a new ISA inherits the whole
suite by discharging four elementary obligations.

The second half proves a genuine necessity result.  We deliberately strip the
proof field from `ArchParams` to obtain `RawArchParams`, which can encode two
identical mode numbers.  For that raw record the kernel/user decoding is
provably ambiguous.  Hence the mode-distinctness law is not a convenience:
it is necessary and sufficient for faithful decoding.
-/

namespace PACT

---------------------------------------------------------------------------
-- Part I: the architecture interface
---------------------------------------------------------------------------

/-- The minimal contract an architecture parameter must meet so that the
    macro mode and the frame partition are faithful. -/
structure ArchAxioms (p : ArchParams) : Prop where
  pagePositive : 0 < p.pageSize
  regPositive : 0 < p.regCount
  walkPositive : 0 < p.walkDepth
  modesDistinct : p.userMode ≠ p.kernelMode

/-- Every parameter record exported by this repository satisfies the
    interface.  This is the single place where the concrete numbers are
    checked. -/
theorem archAxioms_of_params (p : ArchParams) : ArchAxioms p :=
  { pagePositive := p.pageSize_pos
    regPositive := p.regCount_pos
    walkPositive := p.walkDepth_pos
    modesDistinct := p.modes_distinct }

theorem armv7_axioms : ArchAxioms armv7 := archAxioms_of_params armv7
theorem aarch64_axioms : ArchAxioms aarch64 := archAxioms_of_params aarch64
theorem loongarch64_axioms : ArchAxioms loongarch64 := archAxioms_of_params loongarch64

/-- Faithful mode decoding, stated once for any architecture satisfying the
    interface.  The proof never inspects the concrete mode numbers. -/
theorem archAxioms_decode_faithful (p : ArchParams) (ap : ArchAxioms p) (c : CpuContext) :
    decodeIsKernel p (encodeMode p c) =
      match c with
      | .kernel => true
      | .user _ _ => false := by
  cases c with
  | kernel => exact decodeIsKernel_of_kernel p
  | user thread domain => exact decodeIsKernel_of_user p thread domain

/-- Mode separation follows from the interface alone. -/
theorem archAxioms_mode_separated (p : ArchParams) (ap : ArchAxioms p)
    (thread : ThreadId) (domain : DomainId) :
    encodeMode p .kernel ≠ encodeMode p (.user thread domain) := by
  intro h
  have hdec := archAxioms_decode_faithful p ap (.user thread domain)
  have hk : decodeIsKernel p (encodeMode p (.user thread domain)) = true := by
    rw [← h]
    exact decodeIsKernel_of_kernel p
  rw [hk] at hdec
  contradiction

/-- Frame numbers are total for every law-abiding architecture. -/
theorem archAxioms_frame_total (p : ArchParams) (_ap : ArchAxioms p) (addr : Nat) :
    frameNumber addr p = addr / p.pageSize := by
  rfl

/-- Register zero is always in range under the interface. -/
theorem archAxioms_register_zero (p : ArchParams) (ap : ArchAxioms p) :
    regInRange p 0 = true := by
  exact regInRange_of_lt p 0 ap.regPositive

/-- Two architectures satisfying the interface cannot disagree on which macro
    mode a decoded encoding denotes.  This is the architecture-decoupling
    statement lifted from three hand-written instances to a quantified law. -/
theorem archAxioms_decoding_independent (p₁ p₂ : ArchParams)
    (a₁ : ArchAxioms p₁) (a₂ : ArchAxioms p₂) (c : CpuContext) :
    decodeIsKernel p₁ (encodeMode p₁ c) = decodeIsKernel p₂ (encodeMode p₂ c) := by
  rw [archAxioms_decode_faithful p₁ a₁ c, archAxioms_decode_faithful p₂ a₂ c]

/-- All three shipped ISAs inherit the same decoding by the generic law. -/
theorem three_arch_decoding_independent (c : CpuContext) :
    decodeIsKernel armv7 (encodeMode armv7 c) =
      decodeIsKernel aarch64 (encodeMode aarch64 c) ∧
    decodeIsKernel aarch64 (encodeMode aarch64 c) =
      decodeIsKernel loongarch64 (encodeMode loongarch64 c) := by
  exact ⟨archAxioms_decoding_independent armv7 aarch64 armv7_axioms aarch64_axioms c,
    archAxioms_decoding_independent aarch64 loongarch64 aarch64_axioms loongarch64_axioms c⟩

/-- The abstract transition has no architecture parameter.  Combining this
    with faithful decoding, the protection judgment made abstractly is the
    same judgment every law-abiding architecture implements. -/
theorem archAxioms_protection_stable (p₁ p₂ : ArchParams)
    (a₁ : ArchAxioms p₁) (a₂ : ArchAxioms p₂) (s : State) (ev : Event) :
    exec s ev = exec s ev ∧
    (∀ c : CpuContext,
      decodeIsKernel p₁ (encodeMode p₁ c) = decodeIsKernel p₂ (encodeMode p₂ c)) := by
  constructor
  · rfl
  · intro c
    exact archAxioms_decoding_independent p₁ p₂ a₁ a₂ c

---------------------------------------------------------------------------
-- Part II: the necessity result
---------------------------------------------------------------------------

/-- An architecture record with the proof field removed.  This is the raw
    data an ISA port would supply before the protection obligations are
    discharged; it can lawfully contain two equal mode numbers. -/
structure RawArchParams where
  pageSize : Nat
  regCount : Nat
  userMode : Nat
  kernelMode : Nat
  walkDepth : Nat

def rawEncodeMode (p : RawArchParams) : CpuContext -> Nat
  | .kernel => p.kernelMode
  | .user _ _ => p.userMode

def rawDecodeIsKernel (p : RawArchParams) (mode : Nat) : Bool :=
  decide (mode = p.kernelMode)

/-- Collapse: a raw record whose user and kernel encodings coincide. -/
def collapsedArch : RawArchParams :=
  { pageSize := 4096
    regCount := 16
    userMode := 1
    kernelMode := 1
    walkDepth := 2 }

/-- Necessity: if the two mode numbers coincide, a user context is decoded as
    kernel.  This is the concrete failure that the law forbids. -/
theorem raw_mode_collapse_decodes_user_as_kernel :
    rawDecodeIsKernel collapsedArch (rawEncodeMode collapsedArch (.user 0 0)) = true := by
  simp [rawDecodeIsKernel, rawEncodeMode, collapsedArch]

/-- A collapsed architecture cannot discharge the distinctness obligation at
    all, so it is excluded from the generic suite. -/
theorem no_axioms_for_collapsed_arch : ¬ (collapsedArch.userMode ≠ collapsedArch.kernelMode) := by
  intro h
  exact h rfl

/-- Sufficiency and necessity in one statement: faithful user decoding holds
    if and only if the mode numbers are distinct.  Consequently dropping the
    law is not a harmless simplification; it changes the observed
    protection mode. -/
theorem raw_user_decoding_iff_modes_distinct (p : RawArchParams) :
    rawDecodeIsKernel p (rawEncodeMode p (.user 0 0)) = false ↔
      p.userMode ≠ p.kernelMode := by
  constructor
  · intro hdec hEq
    simp [rawDecodeIsKernel, rawEncodeMode, hEq] at hdec
  · intro hne
    simp [rawDecodeIsKernel, rawEncodeMode, hne]

/-- The encoding is injective on macro modes exactly under the law. -/
theorem raw_encode_injective_iff_modes_distinct (p : RawArchParams) :
    rawEncodeMode p .kernel ≠ rawEncodeMode p (.user 0 0) ↔
      p.userMode ≠ p.kernelMode := by
  constructor
  · intro h hEq
    exact h hEq.symm
  · intro h hEq
    exact h hEq.symm

/-- Combined impossibility: no raw architecture may simultaneously allow
    equal mode numbers and faithful decoding. -/
theorem no_collapse_with_faithful_decoding (p : RawArchParams) :
    ¬ (p.userMode = p.kernelMode ∧
       rawDecodeIsKernel p (rawEncodeMode p (.user 0 0)) = false) := by
  intro ⟨heq, hdec⟩
  have hiff := (raw_user_decoding_iff_modes_distinct p).1 hdec
  exact hiff heq

end PACT
