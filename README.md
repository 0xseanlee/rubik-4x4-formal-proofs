# Formal proofs for the 4×4×4 Rubik's Cube

Research by Chi-Hsuan Lee (also known as 0xseanlee).

## Verified result

**`G_SSQTM(4×4×4) ≥ 38`.** Some reachable position of the ordinary six-colour 4×4×4 cube
cannot be solved in 37 single-slice quarter turns. A move turns one layer, outer or inner,
by 90° in either direction, so a half turn costs two. Every orientation of the solved cube
counts as solved.

The proof is written in Lean 4.37.1 and uses only its core library. It contains no `sorry`,
`admit`, `native_decide` or added axiom, and depends on `propext`, `Classical.choice` and
`Quot.sound`.

| Read | For |
|---|---|
| [`PhysicalCube/Statement.lean`](PhysicalCube/Statement.lean) | the complete statement, without imports |
| [`paper/paper.pdf`](paper/paper.pdf) | the argument and its formalisation |
| [`verification/REPORT.md`](verification/REPORT.md) | what was checked, how, and what was not |
| [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md) | who and what produced each part |

## Build

```sh
lake build                       # proof, self-contained statement and axiom audit
lake exe model_tests             # position counts of the Lean model at small depth
verification/recheck_kernels.sh  # two other type checkers and Lean's own replay
```

With [elan](https://github.com/leanprover/elan) installed, the first command fetches the
pinned toolchain. The build has no other dependencies. On four cores it took about three
minutes and 7 GB of memory; the last command takes about six minutes and 8 GB.

## Scope and related work

Only results that satisfy [VERIFICATION.md](VERIFICATION.md) are admitted here. Experiments,
conjectures and upper-bound work stay in the
[original research repository](https://github.com/0xseanlee/rubik-4x4-lower-bounds).

SSTM ≥ 33 and BTM ≥ 30 were announced in the research repository on 17 December 2026 and are
not proved in this repository. Ethan Stanwood's paper and Lean development of 22 December 2026,
[jamf999/rubik-4x4-gods-number-lower-bounds](https://github.com/jamf999/rubik-4x4-gods-number-lower-bounds)
(commit `b585593`), prove BTM ≥ 30 and OBTM ≥ 35 with the Lean kernel alone and SSTM ≥ 33 with
the help of `native_decide`. For SSQTM it computes the bound 38 by the same counting argument
without proving it in Lean. Dates, quotations and what they do and do not show are in
[`publication/PRIORITY_EVIDENCE.md`](publication/PRIORITY_EVIDENCE.md).

The work has not been peer reviewed. DOI pending. No claim of historical priority is made.

## Licence

Copyright 2026 Chi-Hsuan Lee (also known as 0xseanlee).

| Files | Licence |
|---|---|
| Source code: `*.lean`, `Rubik4x4/`, `PhysicalCube/`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `verification/*.py`, `verification/*.sh`, `publication/*.sh`, `.github/`, `.gitignore` | [Apache License 2.0](LICENSE) |
| Paper and documentation: `paper/`, all `*.md` files, `CITATION.cff`, `publication/zenodo-metadata.json`, `verification/logs/`, `verification/original-sources.sha256`, `SHA256SUMS` | [CC BY 4.0](LICENSE-CC-BY-4.0) |

The repository contains no third-party code or text. The Lean toolchain, which the build
fetches and which is not redistributed here, is itself under the Apache License 2.0. Nothing was
copied from Stanwood's repository, which carries no licence. The material was produced with
extensive use of AI systems ([AI_DISCLOSURE.md](AI_DISCLOSURE.md)); the licences are granted by
Chi-Hsuan Lee (also known as 0xseanlee) to the extent of his rights in it.
