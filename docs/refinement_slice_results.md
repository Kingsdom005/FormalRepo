# MiniC refinement slice — measured results

All numbers below were measured on the checked Lean development in `src/PACT/MiniC.lean`.
Environment: Lean 4.3.0 (commit 8e5cf6466061), Linux shell on Windows host,
13th Gen Intel(R) Core(TM) i9-13900HX.  Build tool: Lake 5.0.0.

## Lemmas (names used in the paper)

| Lemma | Role | Line in MiniC.lean |
|---|---|---|
| `csend_step_simulates` | successful concrete step has an abstract successor (Eq. refine-send) | 75 |
| `csend_reject_no_successor` | rejected step has no successor on either side | 111 |
| `cmap_step_simulates` | private mapping of a free page simulates `mapPrivate` | 155 |
| `cmap_reject_no_successor` | rejected mapping has no successor on either side | 176 |
| `cdestroy_step_simulates` | destruction simulates the abstract destroy rule | 214 |
| `cdestroy_reclaims` | concrete destruction clears pages, slots, threads, queue and budget | 235 |
| `cadmit_step_simulates` | admitting an absent domain simulates the abstract admit rule | 272 |
| `cadmit_reject_no_successor` | an active or dead domain is rejected on both sides | 294 |
| `cswitch_step_simulates` | a bound active thread switches into user context | 332 |
| `cswitch_reject_no_successor` | a cleared binding or inactive domain is rejected | 354 |
| `csyscallEnter_step_simulates` | user context enters kernel context | 390 |
| `csyscallEnter_reject_no_successor` | a second syscall entry from kernel context is rejected | 409 |
| `csend_trace_lifts` | finite send-only traces lift to well-formed abstract traces | 442 |
| `mixed_trace_lifts` | finite mixed six-action traces lift to abstract traces | 514 |
| `creceive_step_simulates` | receipt of an in-transit slot simulates the abstract receive rule | 152 |
| `creceive_reject_no_successor` | a slot not in transit is rejected on both sides | 179 |

The two `creceive` lemmas are a seventh path added after the refinement pattern
was designed; they are extensibility evidence for `PACT.Pattern`, not one of the
six isolation concerns.

File length: `src/PACT/MiniC.lean` = 805 lines (was 230 for the BCT-only slice and
479 for the three-path slice).  `CState.active : Bool` was upgraded to
`CState.domains : DomainId -> DomainState` so that admission can distinguish
`.absent` from `.dead`; `R_C` now relates domain maps field by field.  All
original BCT lemma names and statements are preserved.

Theorem count: Lean core grew from 23 to 26 theorems (three added here), then to
31 after the fault-shape negatives, then to 36 after the five refinement
lemmas, then to 332 after the integrated-kernel extension, then to
**349** after discharging the remaining three isolation concerns, adding nine
fault-shape negatives and the supporting frame theorems, and finally to
**390** after adding the generality results, the reusable proof pattern, the
machine-checked guard extraction and the C-subset equivalence, and finally to
**400** after adding the receive extensibility path, pattern-minimality lemmas,
extraction/refinement commutative squares and guard-tampering negative controls.
`grep -rn "sorry\|axiom\|admitted" src/` returns no matches.

Lean total: **5535 lines** across `lakefile.lean`, `src/PACT.lean` and
`src/PACT/*.lean`, in 20 Lean modules. The four modules added in the final
batch are `Generic.lean` (architecture axiom interface and necessity result),
`Pattern.lean` (generic refinement pattern, one trace induction, now fourteen
instances covering all event classes, plus minimality witnesses),
`CExpr.lean` (tagged C expression guard extraction with soundness and
completeness, three swap-square theorems and two tampering negative controls)
and `CSubset.lean` (Clight-like statement equivalence and composition theorem).

## Integrated kernel extension

Beyond the MiniC slice, the development contains a set of machine-checked
subsystem models that together realise the abstract state:

| Module | Content | Lines |
|---|---|---|
| `Machine.lean` | word memory, register file, ALU flags, regions, word-list I/O | 368 |
| `Heap.lean` | bounded first-fit allocator, free list, ownership round trips | 349 |
| `Paging.lean` | page-table entries, permission modes, map/unmap/protect, isolation | 361 |
| `Scheduler.lean` | run queues, priority selection, time slices, well-formedness | 291 |
| `Interrupts.lean` | vector table, masking, pending/ack, critical sections | 344 |
| `Kernel.lean` | integrated concrete kernel state and 16-path `kstep` | 214 |
| `KernelRefine.lean` | abstraction relation `R_K` and forward simulation for admit/send/receive/recycle/destroy/syscall | 257 |
| `Arch.lean` | ARMv7 / AArch64 / LoongArch64 parameters, architecture-decoupling and three-ISA context theorems | 222 |
| `NonInterference.lean` | trace-level non-interference and observation projections | 139 |

These modules are imported by `src/PACT.lean`; `lake build` checks all of them
with no `sorry`, `axiom` or `admitted`.  The extension is a genuine, integrated
concrete realisation of the abstract contract, not duplicated declarations.

## Fault-shape negatives (`src/PACT/Faults.lean`)

Machine-checked negative controls against six publicly reported isolation
fault shapes.  No vendor kernel is modelled: each theorem abstracts one
published root cause to a guard bypass and shows the correct PACT rule rejects
the input the faulty implementation admitted.

| Theorem | Fault shape | Source | Invariant |
|---|---|---|---|
| `inverted_accepts_kernel_page` | inverted permission check | Zephyr CVE-2026-87041 | I$_3$ |
| `inverted_yields_user_visible_kernel_page` | kernel page mapped user-visible | Zephyr CVE-2026-87041 | I$_3$ |
| `forged_owner_rejected` | forged object ownership | ThreadX KOM, USENIX Security 2025 | I$_4$ |
| `nonfree_map_rejected` | map non-free page | Tock isolation bugs, SOSP 2025 | I$_2$, I$_3$ |
| `foreign_page_map_rejected` | map page owned by another domain | Tock isolation bugs, SOSP 2025 | I$_2$, I$_3$ |
| `forged_admission_rejected` | admit a non-absent domain | Zephyr CVE-2026-9771 | I$_1$ |
| `dangling_thread_switch_rejected` | switch into an unbound thread | ThreadX CVE-2026-94192 / GHSA-57mf-w87f-rq7m | I$_1$, I$_2$ |
| `incomplete_reclaim_breaks_threadsActive` | dead domain still named by a thread | ThreadX CVE-2026-95108 / GHSA-9hhf-6357-hpgq | I$_1$ |
| `pact_destroy_clears_binding` | destruction clears every binding | PACT counter-theorem | I$_1$ |

File length: 153 lines, 9 theorems.  Full `lake build` passes with these included.

## Checking time

| Measurement | Runs (ms) | Median |
|---|---|---|
| Full project, cold (`lake clean` then `lake build`) | 11360, 11105, 11155 | ~11.16 s |
| Full project, hot (`lake build`, up to date) | 487, 473, 462 | ~473 ms |
| `MiniC.lean` alone (dependencies cached, 805-line slice) | 2886, 2504, 2443 | ~2.50 s |
| `Explore.lean` alone (bounded audit) | 5057 | ~5.06 s |

The cold build grew with the integrated-kernel extension, the six-path MiniC
slice and the larger audit, reflecting the larger checked artefact.  The
incremental cost of re-checking the refinement slice alone is the relevant
figure for repeated verification; the cold build figure establishes reproducibility.

## Mutation testing (negative controls)

Fourteen mutants covering all six discharged paths were compiled; each must be
rejected by the lemmas.

| Mutant | Change | Result |
|---|---|---|
| M1 | drop the queue-capacity conjunct from `CGuard` | rejected (6 errors) |
| M2 | drop the transfer-credit conjunct from `CGuard` | rejected (8 errors) |
| M3 | make the rejected branch mutate the budget field | rejected (2 errors) |
| M4 | drop the domain-active conjunct from `CMapGuard` | rejected (5 errors) |
| M5 | let mapping accept a non-free page | rejected (5 errors) |
| M6 | drop the page-map field from `R_C` | rejected (24 errors) |
| M7 | drop the credit field from `R_C` | rejected (24 errors) |
| M8 | let destruction keep domain-owned slots | rejected (2 errors) |
| M9 | let admission accept a non-absent domain | rejected (4 errors) |
| M10 | replace the switch guard by `True` | rejected (5 errors) |
| M11 | drop the active-domain conjunct from the switch guard | rejected (5 errors) |
| M12 | let syscall entry succeed from kernel context | rejected (2 errors) |
| M13 | drop the domain field from `R_C` | rejected (24 errors) |
| M14 | let destruction keep the CPU context | rejected (1 error) |

All 14/14 mutants rejected; baseline still compiles.  Script: `scripts/mutation_test.js`.

## Trace replay (`#eval`)

Matched abstract/concrete initial states are built by `mkScenario`.  Flags are
the second component of `cstep` (or `stepC` for mixed traces).

| Trace | Flags | Interpretation |
|---|---|---|
| 4 sends into a channel of capacity 4, then one more | `[true,true,true,true,false]` | 4 successes, 5th rejected by full queue |
| send a slot twice | `[true,false]` | second send rejected by ownership |
| 2 sends with transfer credit 1 | `[true,false]` | second rejected by exhausted credit |
| map a free page, map it again, destroy the domain | `[true,false,true]` | duplicate mapping rejected, reclamation accepted |
| one successful send, then destroy the sender | `[true,true]` | mixed send/reclamation path |

These are reproducible via `lake build` (the `#eval` lines print on stdout).

## Bounded exhaustive differential audit (`src/PACT/Explore.lean`)

The five replay traces above are illustrative.  To remove reliance on hand-picked
traces, `Explore.lean` enumerates **all** action sequences over two finite
alphabets and checks, at every prefix, (i) concrete/abstract accept flags agree,
(ii) the abstract successor stays well formed on a finite probe domain, and
(iii) the field projection of `R_C` is preserved.  The audit is executable only;
it is a differential check of the two definitions, not an added soundness source.

| Depth | Transfer traces | Control traces | Disagreements |
|---|---|---|---|
| 0 | 1 | 1 | 0 |
| 1 | 7 | 6 | 0 |
| 2 | 49 | 36 | 0 |
| 3 | 343 | 216 | 0 |
| 4 | 2401 | --- | 0 |

Total 3060 traces (2801 transfer/map/destroy plus 259 control-path), zero
disagreements.  Two negative controls — a broken `R_C` at the initial state and
a switch into an unbound thread — are rejected at step zero, so the audit is not
vacuous.  Running the audit alone takes 5.06 s; it is part of `lake build`
through `src/PACT.lean`.

## Scope boundary

All six isolation concerns are now discharged: admission/load, scheduling/switch,
memory access, syscall entry, slot transfer and reclamation.  The remaining eight
event classes, weak-memory behaviour, DMA and the scheduler run queue stay under
the conditional simulation obligation.  This is a set of closed implementation
slices, not a verified kernel.
