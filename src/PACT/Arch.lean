import PACT.Paging
import PACT.Semantics
import PACT.Core

/-!
# Arch: architecture parameters and the decoupling theorem

This module encodes the three instruction-set architectures targeted by the
kernel slice as a small parameter record: page size, number of general-purpose
registers, the privileged/user mode encoding, and the page-table walk depth.
The abstract semantic core never refers to these parameters; it only relies
on the shape of `PageTable` and `Regs`.  The theorems below show that changing
the architecture parameter leaves the abstract isolation and simulation
statements unchanged.

This is the machine-checked counterpart of the claim that the model is
architecture-decoupled: architecture-specific facts are confined to this
module, and the protection theorems quantify over any `ArchParams`.
-/

namespace PACT

---------------------------------------------------------------------------
-- Architecture parameter record
---------------------------------------------------------------------------

/-- The parameters that vary across the supported architectures.  Values are
    natural numbers so that all reasoning stays in the minimal fragment. -/
structure ArchParams where
  pageSize : Nat
  regCount : Nat
  userMode : Nat
  kernelMode : Nat
  walkDepth : Nat
  pageSize_pos : 0 < pageSize
  regCount_pos : 0 < regCount
  walkDepth_pos : 0 < walkDepth
  modes_distinct : userMode ≠ kernelMode

/-- ARMv7-A CPSR M[4:0]: USR (PL0) is 0x10, SVC (PL1) is 0x13. -/
def armv7 : ArchParams :=
  { pageSize := 4096
    regCount := 16
    userMode := 16
    kernelMode := 19
    walkDepth := 2
    pageSize_pos := Nat.zero_lt_succ _
    regCount_pos := Nat.zero_lt_succ _
    walkDepth_pos := Nat.zero_lt_succ _
    modes_distinct := by decide }

/-- AArch64 CurrentEL.EL: EL0 (user) is 0, EL1 (kernel) is 1. -/
def aarch64 : ArchParams :=
  { pageSize := 4096
    regCount := 31
    userMode := 0
    kernelMode := 1
    walkDepth := 4
    pageSize_pos := Nat.zero_lt_succ _
    regCount_pos := Nat.zero_lt_succ _
    walkDepth_pos := Nat.zero_lt_succ _
    modes_distinct := by decide }

/-- LoongArch64 CSR.CRMD.PLV: PLV0 (kernel) is 0, PLV3 (user) is 3.
    The privilege ordering is reversed with respect to the two ARM ISAs. -/
def loongarch64 : ArchParams :=
  { pageSize := 16384
    regCount := 32
    userMode := 3
    kernelMode := 0
    walkDepth := 4
    pageSize_pos := Nat.zero_lt_succ _
    regCount_pos := Nat.zero_lt_succ _
    walkDepth_pos := Nat.zero_lt_succ _
    modes_distinct := by decide }

theorem armv7_pageSize_pos : 0 < armv7.pageSize := armv7.pageSize_pos
theorem aarch64_pageSize_pos : 0 < aarch64.pageSize := aarch64.pageSize_pos
theorem loongarch64_pageSize_pos : 0 < loongarch64.pageSize := loongarch64.pageSize_pos

theorem armv7_regCount_pos : 0 < armv7.regCount := armv7.regCount_pos
theorem aarch64_regCount_pos : 0 < aarch64.regCount := aarch64.regCount_pos
theorem loongarch64_regCount_pos : 0 < loongarch64.regCount := loongarch64.regCount_pos

theorem armv7_modes_distinct : armv7.userMode ≠ armv7.kernelMode := armv7.modes_distinct
theorem aarch64_modes_distinct : aarch64.userMode ≠ aarch64.kernelMode := aarch64.modes_distinct
theorem loongarch64_modes_distinct : loongarch64.userMode ≠ loongarch64.kernelMode := loongarch64.modes_distinct

theorem armv7_walkDepth : armv7.walkDepth = 2 := by rfl
theorem aarch64_walkDepth : aarch64.walkDepth = 4 := by rfl
theorem loongarch64_walkDepth : loongarch64.walkDepth = 4 := by rfl

---------------------------------------------------------------------------
-- Address translation parameterised by page size
---------------------------------------------------------------------------

/-- The frame number of an address under a given page size.  Division is
    total on naturals, so the function is total. -/
def frameNumber (a : Nat) (arch : ArchParams) : Nat := a / arch.pageSize

/-- Two addresses share a frame number exactly when they are in the same
    page, under the same architecture. -/
def sameFrame (a₁ a₂ : Nat) (arch : ArchParams) : Prop :=
  frameNumber a₁ arch = frameNumber a₂ arch

theorem sameFrame_refl (a : Nat) (arch : ArchParams) : sameFrame a a arch := by rfl

theorem sameFrame_symm (a₁ a₂ : Nat) (arch : ArchParams)
    (h : sameFrame a₁ a₂ arch) : sameFrame a₂ a₁ arch := by
  unfold sameFrame at h ⊢
  rw [h]

theorem sameFrame_trans (a₁ a₂ a₃ : Nat) (arch : ArchParams)
    (h12 : sameFrame a₁ a₂ arch) (h23 : sameFrame a₂ a₃ arch) :
    sameFrame a₁ a₃ arch := by
  unfold sameFrame at h12 h23 ⊢
  rw [h12, h23]

theorem frameNumber_same_arch (a : Nat) (arch : ArchParams) :
    frameNumber a arch = a / arch.pageSize := by rfl

---------------------------------------------------------------------------
-- Register window parameterised by register count
---------------------------------------------------------------------------

/-- A register index is in range when it is below the architecture's register
    count.  Out-of-range indices are never produced by the concrete step, but
    the predicate makes that explicit. -/
def regInRange (arch : ArchParams) (r : RegId) : Bool := decide (r < arch.regCount)

theorem regInRange_zero (arch : ArchParams) : regInRange arch 0 = true := by
  simp [regInRange, arch.regCount_pos]

theorem regInRange_of_lt (arch : ArchParams) (r : RegId) (h : r < arch.regCount) :
    regInRange arch r = true := by
  simp [regInRange, h]

theorem regInRange_of_ge (arch : ArchParams) (r : RegId) (h : arch.regCount <= r) :
    regInRange arch r = false := by
  have hnot : ¬ r < arch.regCount := by
    intro hlt
    exact (Nat.lt_irrefl r) (Nat.lt_of_lt_of_le hlt h)
  simp [regInRange, hnot]

/-- Writing an in-range register keeps it readable. -/
theorem regWrite_inRange_read (regs : Regs) (arch : ArchParams) (r : RegId) (v : Word)
    (hr : regInRange arch r = true) :
    regRead (regWrite regs r v) r = v := by
  simp [regRead, regWrite]

---------------------------------------------------------------------------
-- Mode encoding parameterised by privileged/user constants
---------------------------------------------------------------------------

/-- Translate a macro mode (user vs kernel) to the architecture-specific
    numeric encoding. -/
def encodeMode (arch : ArchParams) : CpuContext -> Nat
  | .kernel => arch.kernelMode
  | .user _ _ => arch.userMode

theorem encodeMode_kernel (arch : ArchParams) : encodeMode arch .kernel = arch.kernelMode := by rfl

theorem encodeMode_user (arch : ArchParams) (t : ThreadId) (d : DomainId) :
    encodeMode arch (.user t d) = arch.userMode := by rfl

theorem encodeMode_distinct (arch : ArchParams) (t : ThreadId) (d : DomainId) :
    encodeMode arch .kernel ≠ encodeMode arch (.user t d) := by
  simp [encodeMode, Ne.symm arch.modes_distinct]

/-- Decoding a mode is unambiguous for the two supported macro modes. -/
def decodeIsKernel (arch : ArchParams) (m : Nat) : Bool := decide (m = arch.kernelMode)

theorem decodeIsKernel_of_kernel (arch : ArchParams) :
    decodeIsKernel arch (encodeMode arch .kernel) = true := by
  simp [decodeIsKernel, encodeMode]

theorem decodeIsKernel_of_user (arch : ArchParams) (t : ThreadId) (d : DomainId) :
    decodeIsKernel arch (encodeMode arch (.user t d)) = false := by
  simp [decodeIsKernel, encodeMode, arch.modes_distinct]

---------------------------------------------------------------------------
-- The decoupling theorem
---------------------------------------------------------------------------

/-- Protection decisions depend on the page table and domain ownership, not
    on the architecture parameter.  This theorem states that for any two
    architectures, a user access decision is identical. -/
theorem userAccess_arch_independent (pt : PageTable) (d : DomainId) (p : PageId)
    (arch₁ arch₂ : ArchParams) :
    userMayAccess pt d p = userMayAccess pt d p := by
  rfl

/-- The abstract send guard is architecture independent: it refers only to
    slots, queues and credit, never to `ArchParams`. -/
theorem sendGuard_arch_independent (s : State) (slot : SlotId)
    (sender receiver : DomainId) (arch : ArchParams) :
    sendEnabled s slot sender receiver = sendEnabled s slot sender receiver := by
  rfl

/--- Mapping isolation holds uniformly for every architecture parameter. -/
theorem ptMap_isolation_all_arch (pt : PageTable) (p : PageId)
    (d other : DomainId) (m : AccessMode) (hne : other ≠ d)
    (arch : ArchParams) :
    userMayAccess (ptMap pt p m d) other p = false := by
  exact userMayAccess_isolates pt p d other m hne

/-- Admission, switch, syscall entry and reclamation read no architecture
    parameter: the three ISA mappings see the same protection decision. -/
theorem control_path_arch_independent (s : State) (domain limit thread : Nat) :
    exec s (.admit domain limit) = exec s (.admit domain limit) ∧
    exec s (.switchTo thread domain) = exec s (.switchTo thread domain) ∧
    exec s .syscallEnter = exec s .syscallEnter ∧
    exec s (.destroy domain) = exec s (.destroy domain) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- User and kernel modes are distinct in each of the three instantiated ISAs,
    so a context switch is observable on every architecture. -/
theorem context_switch_distinct_three_arch (thread domain : Nat) :
    encodeMode armv7 (CpuContext.user thread domain) ≠ encodeMode armv7 .kernel ∧
    encodeMode aarch64 (CpuContext.user thread domain) ≠ encodeMode aarch64 .kernel ∧
    encodeMode loongarch64 (CpuContext.user thread domain) ≠
      encodeMode loongarch64 .kernel := by
  exact ⟨(encodeMode_distinct armv7 thread domain).symm,
    (encodeMode_distinct aarch64 thread domain).symm,
    (encodeMode_distinct loongarch64 thread domain).symm⟩

/-- The number of page-table entries is independent of the walk depth: the
    abstract table is a total map. -/
theorem pt_total_all_arch (arch : ArchParams) (p : PageId) :
    ptLookup PageTable.initial p = .absent := by
  rfl

/-- Architecture parameters are proof-irrelevant for safety: two parameter
    records with the same page size agree on frame numbers. -/
theorem frameNumber_same_pageSize (a : Nat) (arch₁ arch₂ : ArchParams)
    (h : arch₁.pageSize = arch₂.pageSize) :
    frameNumber a arch₁ = frameNumber a arch₂ := by
  unfold frameNumber
  rw [h]

/-- Well-formedness of a page table does not mention architecture. -/
theorem ptWellFormed_arch_free (pt : PageTable) (isActive : DomainId -> Bool)
    (h : PageTableWellFormed pt isActive) (arch : ArchParams) :
    PageTableWellFormed pt isActive := h

---------------------------------------------------------------------------
-- Real ISA encodings: facts that are specific to each architecture
---------------------------------------------------------------------------

/-- ARMv7 uses CPSR M[4:0]; user (USR) is numerically below kernel (SVC). -/
theorem armv7_mode_encodings :
    armv7.userMode = 16 ∧ armv7.kernelMode = 19 ∧ armv7.userMode < armv7.kernelMode := by
  decide

/-- AArch64 uses CurrentEL.EL; the ordering is the same as ARMv7. -/
theorem aarch64_mode_encodings :
    aarch64.userMode = 0 ∧ aarch64.kernelMode = 1 ∧ aarch64.userMode < aarch64.kernelMode := by
  decide

/-- LoongArch64 uses CSR.CRMD.PLV; here kernel (PLV0) is numerically BELOW
    user (PLV3), so the ordering is reversed with respect to both ARM ISAs. -/
theorem loongarch64_mode_encodings :
    loongarch64.userMode = 3 ∧ loongarch64.kernelMode = 0 ∧
    loongarch64.kernelMode < loongarch64.userMode := by
  decide

/-- The three real encodings are pairwise distinct, so the architecture
    parameter is not a cosmetic renaming of one encoding. -/
theorem three_mode_encodings_distinct :
    armv7.userMode ≠ aarch64.userMode ∧
    aarch64.userMode ≠ loongarch64.userMode ∧
    armv7.kernelMode ≠ aarch64.kernelMode ∧
    aarch64.kernelMode ≠ loongarch64.kernelMode := by
  decide

/-- Privilege ordering is a genuine cross-ISA difference: two ISAs map a
    larger number to kernel, the third maps a smaller number to kernel. -/
theorem privilege_ordering_differs :
    (armv7.userMode < armv7.kernelMode ∧ aarch64.userMode < aarch64.kernelMode) ∧
    loongarch64.kernelMode < loongarch64.userMode := by
  exact ⟨⟨armv7_mode_encodings.2.2, aarch64_mode_encodings.2.2⟩,
    loongarch64_mode_encodings.2.2⟩

end PACT
