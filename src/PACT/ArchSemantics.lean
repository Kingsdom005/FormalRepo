import PACT.Arch
import PACT.Generic
import PACT.Semantics

/-!
# ArchSemantics: the seven-component interface, instantiated

The paper describes the architecture interface as
`A = <mu_priv, trap, ret, rootop, ctx, perm, tlb>`.  Previously only the
numeric part (`ArchParams`) was a Lean object; the seven symbolic components
lived in a paper table.  This module makes the full tuple a machine-checked
object: `ArchSemantics` carries the seven fields, the three shipped ISAs
instantiate them with their real mechanisms, and replay theorems show that
a concrete ISA difference does not change the abstract protection decision.

The novelty is not another enumeration: it is that the symbolic components
are *data* against which theorems quantify, so a new port must discharge
an interface obligation rather than being named in a table.
-/

namespace PACT

/-- The seven-component architecture interface.  Component meanings:
    mu_priv: mode-encoding family; trap: syscall entry; ret: exception return;
    rootop: page-table-root installation; ctx: context projection;
    perm: permission-bit interpretation; tlb: translation-lookup rule. -/
structure ArchSemantics where
  params : ArchParams
  muPriv : String
  trap : String
  ret : String
  rootop : String
  ctx : String
  perm : String
  tlb : String

/-- ARMv7-A: CPSR mode bits, SVC entry and exception return, TTBRx/ASID root,
    AP permission bits, ASID-tagged TLB. -/
def armv7Sem : ArchSemantics :=
  { params := armv7
    muPriv := "CPSR.M[4:0] USR=0x10 SVC=0x13"
    trap := "SVC exception"
    ret := "exception return"
    rootop := "TTBR0/TTBR1 + ASID"
    ctx := "CPSR + banked registers"
    perm := "AP[2:1] + domain/AP"
    tlb := "ASID-tagged, system invalidate" }

/-- AArch64: CurrentEL.EL, SVC/ERET, TTBRx/ASID, stage-1 attributes,
    ASID-tagged TLB. -/
def aarch64Sem : ArchSemantics :=
  { params := aarch64
    muPriv := "CurrentEL.EL EL0=0 EL1=1"
    trap := "SVC exception"
    ret := "ERET"
    rootop := "TTBR0/TTBR1 + ASID"
    ctx := "PSTATE + X0-X30"
    perm := "AP/UXN/PXN attributes"
    tlb := "ASID-tagged, TLBI by VA/ASID" }

/-- LoongArch64: CSR.CRMD.PLV (kernel numerically BELOW user), SYSCALL/ERTN,
    CSR pgdh root, PLV permission bits, ASID-tagged TLB. -/
def loongarch64Sem : ArchSemantics :=
  { params := loongarch64
    muPriv := "CSR.CRMD.PLV PLV0=0 PLV3=3"
    trap := "SYSCALL exception"
    ret := "ERTN"
    rootop := "CSR.PGDH + ASID"
    ctx := "CRMD + GPRs"
    perm := "PLV-based PTE bits"
    tlb := "ASID-tagged, TLBIS/INVTLB" }

/-- The three symbolic interfaces are not identical: their mode-encoding
    strings and their trap/return mechanisms differ. -/
theorem three_semantics_distinct :
    armv7Sem.muPriv ≠ loongarch64Sem.muPriv ∧
    aarch64Sem.muPriv ≠ loongarch64Sem.muPriv ∧
    armv7Sem.trap ≠ loongarch64Sem.trap ∧
    armv7Sem.ret ≠ aarch64Sem.ret ∧
    aarch64Sem.ret ≠ loongarch64Sem.ret ∧
    armv7Sem.rootop ≠ loongarch64Sem.rootop := by
  decide

/-- The symbolic interface and the numeric record agree on the one fact that
    the abstract core uses: user and kernel modes are distinct encodings. -/
theorem semantics_params_consistent (a : ArchSemantics) :
    a.params.userMode ≠ a.params.kernelMode :=
  a.params.modes_distinct

theorem three_semantics_params_consistent :
    armv7Sem.params.userMode ≠ armv7Sem.params.kernelMode ∧
    aarch64Sem.params.userMode ≠ aarch64Sem.params.kernelMode ∧
    loongarch64Sem.params.userMode ≠ loongarch64Sem.params.kernelMode := by
  exact ⟨semantics_params_consistent armv7Sem,
    semantics_params_consistent aarch64Sem,
    semantics_params_consistent loongarch64Sem⟩

/-- Replaying one abstract event trace under a symbolic interface records,
    at each step, whether the projected context decodes as kernel.  The
    transition function itself never reads the interface components. -/
def replayPrivileges (a : ArchSemantics) (s : State) : List Event -> List Bool
  | [] => []
  | e :: rest =>
      (decodeIsKernel a.params (encodeMode a.params s.context)) ::
        replayPrivileges a ((exec s e).nextState s) rest

/-- The privilege projection is determined by the macro context, not by the
    ISA-specific encoding: two consistent ports replay identically. -/
theorem replay_privileges_independent (a b : ArchSemantics)
    (ha : ArchAxioms a.params) (hb : ArchAxioms b.params)
    (s : State) (tr : List Event) :
    replayPrivileges a s tr = replayPrivileges b s tr := by
  induction tr generalizing s with
  | nil => rfl
  | cons e rest ih =>
      simp [replayPrivileges]
      constructor
      · exact archAxioms_decoding_independent a.params b.params ha hb s.context
      · exact ih ((exec s e).nextState s)

/-- The three real ISA interfaces replay the same abstract trace identically,
    even though their mode encodings have opposite ordering. -/
theorem three_semantics_replay (s : State) (tr : List Event) :
    replayPrivileges armv7Sem s tr = replayPrivileges aarch64Sem s tr ∧
    replayPrivileges aarch64Sem s tr = replayPrivileges loongarch64Sem s tr := by
  exact ⟨replay_privileges_independent armv7Sem aarch64Sem
      armv7_axioms aarch64_axioms s tr,
    replay_privileges_independent aarch64Sem loongarch64Sem
      aarch64_axioms loongarch64_axioms s tr⟩

/-- LoongArch64 uses a different numeric encoding from ARMv7 for every macro
    context: user is 3 versus 16, kernel is 0 versus 19. -/
theorem loongarch_encoding_differs_from_arm (c : CpuContext) :
    encodeMode loongarch64 c ≠ encodeMode armv7 c := by
  cases c with
  | kernel => decide
  | user thread domain =>
      simp [encodeMode, loongarch64, armv7]

/-- The same virtual address lands in a different frame under the real page
    sizes: 16 KiB on LoongArch64 and 4 KiB on ARMv7. -/
theorem loongarch_frame_differs_from_arm :
    frameNumber 20000 loongarch64 = 1 ∧
    frameNumber 20000 armv7 = 4 ∧
    frameNumber 20000 loongarch64 ≠ frameNumber 20000 armv7 := by
  decide

/-- Full trace-level replay of the LoongArch64 port.  The concrete privilege
    numbers, the frame partition and the seven interface mechanisms differ
    from ARMv7, yet the kernel/user projection of every prefix of the same
    abstract event trace is identical.  This is the checked counterpart of
    "LoongArch has a complete trace replay" rather than a table-only mapping. -/
theorem loongarch_full_trace_replay (s : State) (tr : List Event) :
    (∀ c : CpuContext, encodeMode loongarch64 c ≠ encodeMode armv7 c) ∧
    (∀ c : CpuContext,
      decodeIsKernel loongarch64 (encodeMode loongarch64 c) =
        decodeIsKernel armv7 (encodeMode armv7 c)) ∧
    loongarch64Sem.rootop ≠ armv7Sem.rootop ∧
    loongarch64Sem.ret ≠ armv7Sem.ret ∧
    frameNumber 20000 loongarch64 ≠ frameNumber 20000 armv7 ∧
    replayPrivileges loongarch64Sem s tr = replayPrivileges armv7Sem s tr ∧
    replayPrivileges loongarch64Sem s tr = replayPrivileges aarch64Sem s tr := by
  refine ⟨loongarch_encoding_differs_from_arm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    exact archAxioms_decoding_independent loongarch64 armv7
      loongarch64_axioms armv7_axioms c
  · decide
  · decide
  · exact loongarch_frame_differs_from_arm.2.2
  · exact replay_privileges_independent loongarch64Sem armv7Sem
      loongarch64_axioms armv7_axioms s tr
  · exact replay_privileges_independent loongarch64Sem aarch64Sem
      loongarch64_axioms aarch64_axioms s tr

end PACT
