# Dated evidence for `G_SSQTM(4×4×4) ≥ 38`

This file lists dates that can be checked. It is not a claim of historical priority.

## This project

"Pushed" is the time GitHub recorded for the push, from the repository activity API. "Commit"
is the committer date, which the committer's own machine sets. All times are UTC. The first
five rows are commits on `main` of https://github.com/0xseanlee/rubik-4x4-lower-bounds .

| Pushed | Commit date | Commit | Content |
|---|---|---|---|
| 2026-12-17 10:52:16 | 2026-12-17 10:52:14 | `16bb35707615fe29018959ee3e643a9ebbc17c3f` | candidate bounds SSTM 33 and BTM 30, with proof and audit (v0.1) |
| 2026-12-20 12:51:21 | 2026-12-20 12:51:21 | `a5f88291f0ef235ef2eba90bcf84683c3f65f631` | **first public statement of SSQTM 38**, with both integers |
| 2026-12-20 17:52:03 | 2026-12-20 17:52:02 | `20f0fffc54a3a291a94f3f358d5bc8684c63ca84` | SSQTM 38 argument, two exact programs, logs |
| 2026-12-22 09:30:44 | 2026-12-22 09:30:42 | `f25c3114a1333a5d49d0aadccb13319f47649e1f` | preprint v1.0.0 |
| 2026-12-22 14:09:32 | 2026-12-22 14:09:23 | `c905536dfc7abb950cf096394f3cada3d0324533` | citation metadata for the preprint |
| 2026-12-25 02:24:49 (commit date) | 2026-12-25 02:24:49 | `eb18c2f7d71d9fda61ce4fdb4153e63710993864` | this repository initialised |

Version 1.0.0 of this repository, commit `cc01007d38a25bcd17e5e2ef69a2253b4773f508`, was released on
GitHub at 2026-12-25 04:45:19 UTC and is archived at https://doi.org/10.5281/zenodo.25620544 . Its
paper says that the contents of Stanwood's repository had not been examined; version 1.0.1 corrects this.

SHA-256 of `preprint/v1.0.0/paper.pdf`:
`f3103899679b3e2b85ef715f1fd2b7f2df1d42e6c9209e9d760b4178636c0c25`.
SHA-256 of the received Lean archive, whose handoff report is dated 24 December 2026:
`2e034f5ea69b8f9553aeaccdbf559ed91ca6b392d4988951b704d1754f14ef8f`.

## Earlier values found

| Source | SSQTM lower bound |
|---|---:|
| T. Rokicki, Domain of the Cube Forum, 18 July 2011, http://forum.cubeman.org/?q=node/view/236 | 37 |

The search of 17 December 2026 is described in
[LITERATURE.md](https://github.com/0xseanlee/rubik-4x4-lower-bounds/blob/main/LITERATURE.md) of
the research repository. A web search and a GitHub repository search on 25 December 2026 found,
apart from Stanwood's computation described below, no published derivation of 38 or more in this
metric, and no other Lean proof for it. Searches cannot
exclude unpublished, unindexed or differently named work.

## Related work: Stanwood, 22 December 2026

Examined on 25 December 2026 in a read-only clone of
https://github.com/jamf999/rubik-4x4-gods-number-lower-bounds at commit
`b5855938971520ad48583e8715552a8f67d4e88d` (SHA-256 of `main.tex`:
`f37db4573218a56198444e155e9f3c29ab9942f05dae66d3809c76d2e851f924`).

* **Author and dates.** Ethan Stanwood, paper "Counting lower bounds for God's number of the
  4×4×4 Rubik's Cube", dated 22 December 2026. GitHub records the repository as created at
  2026-12-22 22:21:23 UTC. Its five commits have commit dates from 2026-12-22 22:21:19 UTC
  (`aa7e20d`, initial release) to 2026-12-23 00:21:25 UTC (`b585593`); the committer's machine
  sets these dates.
* **Lean results there** (Lean 4.37.1 with Mathlib): BTM ≥ 30 (`gods_number_btm_30_kernel`,
  through a quotient of the corner states with 15,309 classes) and OBTM ≥ 35
  (`gods_number_obtm`), checked by the kernel alone; SSTM ≥ 33 (`gods_number_sstm_33`), which
  also uses `native_decide`; and the plain counting bounds BTM ≥ 29 and SSTM ≥ 32.
* **SSQTM.** The subsection "Quarter turns" (Computation `comp:quarter`, Proposition
  `prop:quarter`) gives the bound 38 by counting over one corner state and parity. The abstract
  says that "this result is computed and not proved in Lean". Its minimum,
  516558309204839324658795491559030915072 words against F/2 =
  1007195772852148772763583237324800000000 positions (ratio 0.512868), is the same integer as the
  count of even-cost words in the research repository of this project (`QUARTER-TURNS.md`).

Statements about this project in `main.tex` at that commit, quoted exactly:

| Line | Text |
|---:|---|
| 105 | "The values $30$, $33$ and $38$ were first announced by C.-H.~Lee." |
| 186 | "Lee announced both values, obtained by counting over a corner state, in a research note of 17~December 2026 and a preprint of 22~December 2026~\cite{Lee26}; according to the documentation of that work, its full formal verification is still outstanding." |
| 190 | "Lee's announcement came first, and we claim no priority for the numbers; new are the complete formal proof and the analysis of the limits of the method." |
| 836 | "Lee~\cite{Lee26} obtained the bound $38$ before us by the same argument, and the count given there is equal to the minimum above." |

`Lee26` in its `refs.bib` is the research note of 17 December and preprint v1.0.0 of 22 December,
with the URL of the research repository and the DOI 10.5281/zenodo.25519972. Its section on
code availability names commit `c905536` of that repository.

What this does and does not show:

* It is an acknowledgment by another author, written on 22 December 2026, of the sources known to that author.
  It supports the attribution of the values 30, 33 and 38 to this project's announcements. It is
  not an independent determination of historical priority, and nothing here claims priority.
* The numbers 33 (SSTM) and 30 (BTM) were public in this project on 17 December, and 38 (SSQTM) on
  20 December, before that repository was created.
* This repository has no Lean proof of SSTM ≥ 33 or BTM ≥ 30, and this project must not claim the first formal
  proof of either. Stanwood's are the earliest complete Lean proofs of these two bounds that we
  found. The SSTM ≥ 33 proof uses `native_decide`; Stanwood's paper lists a kernel-only proof as
  open.
* For SSQTM ≥ 38 Stanwood's paper has an exact computation and no Lean proof. The proof in this
  repository is the only proof of that bound checked by a proof assistant that we found.
* Stanwood's remark that the Lean files of this project take the number of positions over the corner
  state and the large count of words as hypotheses (lines 187 and 1566) describes the research
  repository as it was on 22 December. The proof in this repository, created on 25 December, has
  no such hypotheses: it proves in Lean the count of positions and the count of words it uses.
