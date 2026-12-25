# Verification and release policy

Before admitting a theorem: obtain complete original Lean sources and hashes; pin toolchain and dependencies; run a clean `lake build`; audit transitive axioms and exclude sorry, admit, native_decide and custom axioms; review metric definitions, reachability, symmetry, and theorem statement against the physical puzzle; record exact commands, logs and hashes. Independent reproduction is required before labeling a result independently verified. A successful build alone does not validate the model.

First candidate: SSQTM >= 38. Subsequent candidates: SSTM >= 33 and BTM >= 30. Upper bounds remain separate candidates until universal coverage is proved.

Do not publish a DOI or claim historical priority without owner review. Preserve original research history.

## Status

| Theorem | Status | Record |
|---|---|---|
| SSQTM ≥ 38 | All criteria above met on 25 December 2026. Owner review and external peer review outstanding. | [verification/REPORT.md](verification/REPORT.md) |
| SSTM ≥ 33 | Candidate. No Lean proof received. | |
| BTM ≥ 30 | Candidate. No Lean proof received. | |
