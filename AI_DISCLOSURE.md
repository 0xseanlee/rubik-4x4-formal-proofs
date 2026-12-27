# AI disclosure

Research uses AI assistance including Gemini NEON, Claude Code and OpenAI models. Record actual contributions and verification provenance for each release. AI systems are not listed as paper authors. Repository initialization was assisted by ChatGPT. Do not misrepresent AI-generated work as personally performed by the human author.

## SSQTM ≥ 38, releases 1.0.0 and 1.0.1

| Part | Produced by |
|---|---|
| Objectives, coordination, admission policy, decision to publish | Chi-Hsuan Lee (also known as 0xseanlee) |
| Counting argument and exact programs of the earlier research repository | AI-assisted research coordinated by Chi-Hsuan Lee, as stated there |
| `Rubik4x4.lean`, `Rubik4x4/*.lean`, `lean-toolchain` (byte-identical to the archive received) | Gemini (Google), project name NEON |
| `PhysicalCube/*.lean`, `AxiomAudit.lean`, `lakefile.toml`, `.github/`, `verification/` | Claude Code (Anthropic) |
| Verification recorded in `verification/REPORT.md` | Claude Code (Anthropic) |
| Drafts of `paper/`, `publication/`, `README.md` and this section | Claude Code (Anthropic) |
| Release preparation: licence files, reproduction instructions, CI record, release notes, final edits | Claude Code (Anthropic), a second session |
| Examination and citation of Stanwood's related work (paper, `README.md`, `CITATION.cff`, Zenodo metadata, `PRIORITY_EVIDENCE.md`, announcement draft); corrections for release 1.0.1 | Claude Code (Anthropic) |
| Initial README, VERIFICATION and AI_DISCLOSURE files | assisted by ChatGPT (OpenAI) |

The verification is independent of the proof's production in this sense: a different AI
system ran it, with its own cube model, its own statement of the theorem and other type
checkers. It is not a review by a human expert.

Git commits in this repository carry no AI co-author trailers. This file is the record of
AI contributions.
