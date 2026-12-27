# Continuous-integration evidence

Workflow [lean.yml](../.github/workflows/lean.yml), GitHub Actions, commit
`80d67ed4fd8f842ad1aea6b16fa8345cd2c245db`, 25 December 2026 (UTC). The Lean sources of
releases 1.0.0 and 1.0.1 are byte-identical to those of this commit.

| Run | Event | Result |
|---|---|---|
| [51714968968](https://github.com/0xseanlee/rubik-4x4-formal-proofs/actions/runs/51714968968) | pull request | success; log kept in [logs/ci_run_51714968968.log](logs/ci_run_51714968968.log) |
| [51714951034](https://github.com/0xseanlee/rubik-4x4-formal-proofs/actions/runs/51714951034) | push | success |

Release 1.0.0 is commit `cc01007d38a25bcd17e5e2ef69a2253b4773f508` on `main`:

| Run | Result |
|---|---|
| [51724257315](https://github.com/0xseanlee/rubik-4x4-formal-proofs/actions/runs/51724257315) | success |
| [51726687008](https://github.com/0xseanlee/rubik-4x4-formal-proofs/actions/runs/51726687008) | success |

From the kept log: build completed (39 jobs); axiom audit passed with `propext`,
`Classical.choice` and `Quot.sound`; four of four planted faults rejected; nanoda checked
5,028 declarations without errors; con-leche accepted 4,664 declarations; the altered export
was rejected.

GitHub deletes its own copy of run logs after a retention period; the file here remains.
Later commits run the same workflow; see the repository's Actions page.
