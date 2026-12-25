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
the research repository. A web search and a GitHub repository search on 25 December 2026 found no
published proof of 38 or more in this metric and no other Lean proof for it. Searches cannot
exclude unpublished, unindexed or differently named work.

## A related repository that needs the owner's attention

https://github.com/jamf999/rubik-4x4-gods-number-lower-bounds was created on GitHub at
2026-12-22 22:21:23 UTC. Its description reads: "Counting lower bounds for God's number of the
4x4x4 Rubik's Cube. Lean 4 formal proofs: BTM ≥ 30 (kernel), SSTM ≥ 33, OBTM ≥ 35. Paper +
verification programs."

Only this public metadata was seen; the contents were not examined. What follows from the dates:

* The numbers 33 (SSTM) and 30 (BTM) were public in this project on 17 December, five days before
  that repository was created.
* This project has no Lean proof of SSTM ≥ 33 or BTM ≥ 30. It must not claim the first formal
  proof of either.
* The description does not mention a quarter-turn metric. Whether the contents do has to be
  checked before anything is said about being first with SSQTM ≥ 38.
