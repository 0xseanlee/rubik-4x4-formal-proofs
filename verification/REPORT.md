# Verification report: `G_SSQTM(4×4×4) ≥ 38`

Date: 25 December 2026. Performed by Claude Code (Anthropic) for Chi-Hsuan Lee (also known as
0xseanlee). The Lean library under review was written by Gemini (Google), project name NEON.

**Conclusion.** The admission criteria in [VERIFICATION.md](../VERIFICATION.md) are met. The
theorem is proved in Lean from definitions that were checked separately against the physical
puzzle. The review was done by an AI system; no human expert has refereed it.

## 1. Material received

| Item | Value |
|---|---|
| Archive | `Rubik4x4-SSQTM38-lean4.37.1.tar.gz`, 101,159 bytes |
| SHA-256 | `2e034f5ea69b8f9553aeaccdbf559ed91ca6b392d4988951b704d1754f14ef8f`, as stated in the handoff document |
| Internal `SHA256SUMS` | all 18 entries match |
| Dependencies | Lean 4.37.1 core library only; the manifest lists no packages |
| Toolchain used | `lean-4.37.1-linux.tar.zst` from the leanprover/lean4 GitHub release, SHA-256 `dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1`, commit `6be762c4573d467cf3159beda61a8e74cc269a36` |

`Rubik4x4.lean`, `Rubik4x4/*.lean` and `lean-toolchain` in this repository are byte-identical to
the archive ([original-sources.sha256](original-sources.sha256)). The hash of the toolchain was
recorded here; it was not compared with a digest published by the Lean project.

## 2. Results

| Check | Result | Log |
|---|---|---|
| Clean offline build of the archive as received | exit 0 for `lake build` and for `lake build Rubik4x4.KernelSSQTM38` | [archive_build.log](logs/archive_build.log) |
| Clean offline build of this repository | exit 0, 39 jobs, 3 min 23 s, 7.2 GB peak memory on 4 cores | [lake_build.log](logs/lake_build.log) |
| Forbidden words in the Lean proof files | none in 14 files | [scan_sources.py](scan_sources.py) |
| Axioms used by any of the 2,359 project constants | `propext`, `Classical.choice`, `Quot.sound` | [lake_build.log](logs/lake_build.log) |
| The audit rejects bad input | 4 of 4 controls rejected: added axiom, `sorry`, `native_decide`, `implemented_by` | [test_audit.log](logs/test_audit.log) |
| Lean kernel replay of all project modules (`leanchecker`) | accepted | [recheck_kernels.log](logs/recheck_kernels.log) |
| Lean kernel replay of the export from an empty environment | accepted | [export_replay.log](logs/export_replay.log) |
| nanoda (Rust) on the export | accepted, 5,028 declarations | [recheck_kernels.log](logs/recheck_kernels.log) |
| con-leche (written in Lean) on the export | accepted, 4,664 declarations | [recheck_kernels.log](logs/recheck_kernels.log) |
| nanoda on an export with one digit of the count changed | rejected | [recheck_kernels.log](logs/recheck_kernels.log) |
| Independent recomputation of both integers | equal to the Lean values | [independent_counts.log](logs/independent_counts.log) |
| Small-depth position counts of the Lean definitions | equal to an independent model and to published values | [model_tests.log](logs/model_tests.log) |

`lean4lean`, a further checker shipped with the toolchain, could not be used: it rejects the
`.olean` files of this Lean release, including those of Lean itself ("incompatible header"), and
it did not accept an export file. It therefore gives no evidence either way.

## 3. Review of the model

A build only shows that the theorem follows from the definitions. The definitions were
reviewed by reading them and by proving the theorem again for a second set of definitions,
[PhysicalCube/Statement.lean](../PhysicalCube/Statement.lean), written without using the
library's.

| Question | Finding |
|---|---|
| **Pieces and stickers** | 96 stickers, each a cubie position with a face it is visible on. The library stores permutations as packed numbers; `turn_geom` proves for all 3 · 4 · 96 cases that they are the geometric turns of the second model. |
| **Moves (SSQTM)** | One layer, outer or inner, by +90° or −90°. A half turn needs two moves. In the library this is `Metric.valid .SSQTM`: `lo = hi` and angle code 0 or 2. |
| **Reachable positions** | Generated from the solved cube by the 12 layer quarter turns, so no illegal position is counted. |
| **Solved** | The library: a rotation of the solved colouring, 24 cases. The second model: one colour on every face. `isSolved_of_mono` proves that the second implies the first for reachable positions, so the restated theorem is at least as strong. |
| **Centres** | Centre pieces of one colour are indistinguishable, as on the ordinary cube. The proof divides by the (4!)⁶/2 even centre permutations that preserve colours. |
| **Whole-cube rotations** | Free. The proof fixes one corner and shows that each group element is an anchored element followed by one of 24 rotations. |
| **Parity** | Each single-layer quarter turn reverses sign(corners) · sign(wings). Confirmed for all 12 turns by the independent program. An odd number of moves therefore cannot solve a position of even sign, and 37 reduces to 36. |
| **Population** | 720 corner arrangements × 24!/2 wing × 24!/2 centre permutations ÷ (12 · 24⁵) = 725180956453547116389779930873856000000000. The library proves that these positions are reachable and distinct. |
| **Sequence count** | 695226333184532642251446996985524031488000 normalised sequences of even cost ≤ 36. The independent program finds the same integer, and it is the minimum over all 5,103 classes. |
| **Final theorem** | `∃ s, Reachable s ∧ ¬ SolvableIn 37 s`. This is `G_SSQTM ≥ 38`. |

No error was found in the definitions or in the argument.

### Differences from the handoff report

These do not affect the theorem.

1. In the archive, `lake build` does not compile the final theorem, because the root file does
   not import `Rubik4x4.KernelSSQTM38`. It has to be named explicitly. The `lakefile.toml` of
   this repository builds every module by default.
2. The build log in the archive shows replayed modules, not a build from scratch. The logs
   recorded here are from scratch.
3. The report mentions a definition of the outer-block metric. The sources define BTM, SSTM and
   SSQTM only.
4. `Q5103Ops0–2` and `StabilizerData` look machine-generated. The generators are not in the
   archive. This does not matter for correctness, because the kernel checks the data.

## 4. How the checks were run

Builds ran without network access and with an empty environment:

```sh
unshare -rn env -i HOME=<empty directory> PATH=<toolchain>/bin:/usr/bin:/bin LANG=C.UTF-8 LC_ALL=C.UTF-8 lake build
```

`AxiomAudit.lean` runs as part of `lake build`. It walks the types and proof terms of every
project constant, not only of the final theorem. Its log lists 27 compiler-generated helpers
(`_unsafe_rec`, `ctorIdx`) that are exempt from the check for unsafe code; the two final theorems do not
use any unsafe or partial constant. `test_audit.sh` adds one declaration to a copy of
the transfer file: an axiom, a proof by `sorry`, a proof by `native_decide`, or a definition with
`@[implemented_by]`. The audit failed each time and named the planted problem.

`recheck_kernels.sh` runs the other checkers. The replay from an empty environment was run
separately, with `leanchecker --from-export .recheck/ssqtm38.ndjson`. The export contains both
final theorems and everything they use, including the relevant part of Lean's core library.

The independent programs are run with

```sh
python3 -I verification/independent_count.py
python3 -I verification/independent_bfs.py      # needs numpy
```

## 5. What this does not establish

* It is not peer review. A human expert should read at least `PhysicalCube/Statement.lean`.
* It does not cover any other metric. SSTM ≥ 33, BTM ≥ 30 and all upper bounds remain candidates.
* It does not identify a hard position and does not give the exact value.
* It does not support a claim of historical priority; see
  [publication/PRIORITY_EVIDENCE.md](../publication/PRIORITY_EVIDENCE.md).
* The checkers share the mathematics of Lean's type theory. An undiscovered flaw there, in
  the hardware or in the exporter is not excluded.
