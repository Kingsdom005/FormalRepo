# MiniC refinement slice — measured results

All numbers below were measured on the checked Lean development in `src/LARTS/MiniC.lean`.
Environment: Lean 4.3.0 (commit 8e5cf6466061), Linux shell on Windows host,
13th Gen Intel(R) Core(TM) i9-13900HX.  Build tool: Lake 5.0.0.

## Lemmas (names used in the paper)

| Lemma | Role | Line in MiniC.lean |
|---|---|---|
| `csend_step_simulates` | successful concrete step has an abstract successor (Eq. refine-send) | 75 |
| `csend_reject_no_successor` | rejected step has no successor on either side | 112 |
| `cmap_step_simulates` | private mapping of a free page simulates `mapPrivate` | 156 |
| `cmap_reject_no_successor` | rejected mapping has no successor on either side | 178 |
| `cdestroy_step_simulates` | destruction simulates the abstract destroy rule | 216 |
| `cdestroy_reclaims` | concrete destruction clears pages, slots, threads, queue and budget | 241 |
| `csend_trace_lifts` | finite send-only traces lift to well-formed abstract traces | 284 |
| `mixed_trace_lifts` | finite mixed send/map/destroy traces lift to well-formed abstract traces | 347 |

File length: `wc -l src/LARTS/MiniC.lean` = 491 lines (was 230 for the BCT-only slice).
The extension adds `pages` and `threads` to `CState`, two guarded `mapPrivate`
lemmas, two destruction lemmas, and a mixed-trace lifting theorem.  All original
BCT lemma names and statements are preserved.

Theorem count: Lean core grew from 23 to 26 theorems (three added here), then to
31 after the fault-shape negatives, then to 36 after the five refinement
lemmas, and finally to **332** after the integrated-kernel extension.
`grep -rn "sorry\|axiom\|admitted" src/` returns no matches.

Lean total: **4092 lines** across `lakefile.lean`, `src/LARTS.lean` and
`src/LARTS/*.lean`, in 17 modules after adding the bounded exhaustive audit.

## Integrated kernel extension

Beyond the MiniC slice, the development now contains a set of machine-checked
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
| `Arch.lean` | ARMv7 / AArch64 / LoongArch64 parameters and the architecture-decoupling theorem | 222 |
| `NonInterference.lean` | trace-level non-interference and observation projections | 139 |

These modules are imported by `src/LARTS.lean`; `lake build` checks all of them
with no `sorry`, `axiom` or `admitted`.  The extension is a genuine, integrated
concrete realisation of the abstract contract, not duplicated declarations.

## Fault-shape negatives (`src/LARTS/Faults.lean`)

Machine-checked negative controls against three publicly reported isolation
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

File length: 74 lines, 5 theorems.  Full `lake build` passes with these included.

## Checking time

| Measurement | Runs (ms) | Median |
|---|---|---|
| Full project, cold (`lake clean` then `lake build`) | 10904, 10894, 10905 | ~10.90 s |
| Full project, hot (`lake build`, up to date) | 638, 630, 639, 645, 630 | ~634 ms |
| `MiniC.lean` alone (dependencies cached, 491-line slice) | 2293, 2310, 2329 | ~2.31 s |

The cold build grew from ~7.19 s to ~10.90 s after the integrated-kernel
extension and the bounded exhaustive audit, reflecting the larger checked
artefact.

The incremental cost of re-checking the refinement slice alone is the relevant
figure for repeated verification; the cold build figure establishes reproducibility.

## Mutation testing (negative controls)

Eight mutants covering all three discharged paths were compiled; each must be
rejected by the lemmas.

| Mutant | Change | Result |
|---|---|---|
| M1 | drop the queue-capacity conjunct from `CGuard` | rejected (6 errors) |
| M2 | drop the transfer-credit conjunct from `CGuard` | rejected (8 errors) |
| M3 | make the rejected branch mutate the budget field | rejected (2 errors) |
| M4 | drop the domain-active conjunct from `CMapGuard` | rejected (5 errors) |
| M5 | let mapping accept a non-free page | rejected (5 errors) |
| M6 | drop the page-map field from `R_C` | rejected (12 errors) |
| M7 | drop the credit field from `R_C` | rejected (12 errors) |
| M8 | let destruction keep domain-owned slots | rejected (2 errors) |

All 8/8 mutants rejected; baseline still compiles.  Script: `scripts/mutation_test.js`.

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

## Bounded exhaustive differential audit (`src/LARTS/Explore.lean`)

The five replay traces above are illustrative.  To remove reliance on hand-picked
traces, `Explore.lean` enumerates **all** action sequences over a finite alphabet
of seven actions (three sends, two private mappings, two destructions) up to
length four and checks, at every prefix, (i) concrete/abstract accept flags agree,
(ii) the abstract successor stays well formed on a finite probe domain, and
(iii) the field projection of `R_C` is preserved.  The audit is executable only;
it is a differential check of the two definitions, not an added soundness source.

| Depth | Traces enumerated | Agreements | Disagreements |
|---|---|---|---|
| 0 | 1 | 1 | 0 |
| 1 | 7 | 7 | 0 |
| 2 | 49 | 49 | 0 |
| 3 | 343 | 343 | 0 |
| 4 | 2401 | 2401 | 0 |

Total 2801 traces, zero disagreements.  A negative control that breaks `R_C`
in the initial concrete state is rejected at step zero (`stepAgreement = false`),
so the audit is not vacuous.  Running the audit alone takes 4.09 s; it is part of
`lake build` through `src/LARTS.lean`.

## Scope boundary

Three of six isolation concerns are now discharged: bounded channel transfer,
private mapping at admission/load, and domain reclamation.  The remaining
eleven event classes, weak-memory behaviour and DMA stay under the conditional
simulation obligation.  This is a set of closed implementation slices, not a
verified kernel.
