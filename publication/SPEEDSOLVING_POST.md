# Draft announcement for SpeedSolving.com

Not posted. To be posted by the owner after the release, with the DOI added if one exists.

---

**Title:** 4x4x4 God's number: at least 38 in single-slice quarter turns, proved in Lean

Some 4x4x4 position needs at least 38 moves if a move is a quarter turn of one single layer
(outer or inner) and a half turn counts as two. The counting table Tomas Rokicki posted in 2011
gives 37 for this metric.

**How it works.** Fix one corner and look at the other seven. A quarter turn of any single layer
flips the combined parity of corners and wings, so positions of even parity can only be solved in
an even number of moves. I take 720 corner arrangements that behave alike. They have about
7.25 × 10^41 positions of even parity. Only about 6.95 × 10^41 move sequences of length up to 36
lead there, even if no two of them gave the same position. So some position needs more than 36
moves, and by parity more than 37.

**What is checked.** The complete argument, with both numbers, is proved in Lean 4 and passes two
other proof checkers. There is a short file with just the statement, so you can see exactly what
"solved", "reachable" and "move" mean. Solved means one colour per face in any orientation.

**What it is not.** It is a lower bound for this one metric. It says nothing new about outer-block
or block turns, does not give an actual hard scramble, and does not give the exact number. It has
not been peer reviewed.

**Related work.** Independently, Ethan Stanwood's paper of 22 December 2026
(https://github.com/jamf999/rubik-4x4-gods-number-lower-bounds) proves block-turn ≥ 30, outer-block-turn
≥ 35 and single-slice ≥ 33 (half turns allowed) in Lean, and computes the same count for 38 in this
metric without a Lean proof. His paper says that the values 30, 33 and 38 were first announced in my
earlier notes. The Lean proofs of 30 and 33 are his; this post is only about 38.

**AI use.** The Lean proof was written by Gemini and checked by Claude Code, which also wrote the
separate statement and the paper draft. I coordinated the project. Details are in AI_DISCLOSURE.md.

Code and paper: https://github.com/0xseanlee/rubik-4x4-formal-proofs

Corrections are welcome, above all to the statement file and to the list of earlier results.

Chi-Hsuan Lee (also known as 0xseanlee)
