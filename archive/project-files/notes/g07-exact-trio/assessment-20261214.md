# Brainstorm-50 (14 Dec) item 9, "Prove the G07 exact trio": assessment

Read main at 5ba7fa46. Verdict: no structural proof is in reach for any of the three; each one's halt is an exact
equation between two independently growing numbers, which is what each status.json's own "proof" field already says
("Collatz-hard"). "exact" in HALTING_ODDS means "no random element in the model", not "an invariant exists".

- 1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE: Lean already proves halts_iff (halts iff the [1]-orbit of `sweep` fails).
  A halt needs a jump remnant r = x - z0/2 - 1 equal to 1 (or two similar shapes). New: congruence screen over the
  358 jumps to 10^2000 steps: for every m <= 100 some remnant is 1 mod m; the first misses (109, 139, 165, 173, 177)
  match chance. No congruence route. Patch: merge-train/incoming/g07-trio-congruence.patch.
- 1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---: a halt needs a chain of timing coincidences (birth mid-hop next to a
  single-copy block, a later triple, a birth on exactly that visit, a queue that brings a 0). The block left of a
  mid-hop cursor can be a remnant of a block split by an older stranded cursor, so "never a single copy" is itself a
  timing coincidence, not a shape invariant.
- 1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD: a halt needs n ~ 4*b1 + 3 (exact fit of the block and the first tail
  block at a signal event); the signal event map is not affine and is not known in closed form.

Possible (non-deciding) follow-up: for the first machine, a Lean lemma that every failure of the orbit happens at a
jump with r = 1 (or the other two shapes). Est. 2+ days, decides nothing.

## 15 Dec follow-up: the Lean reduction is done
lean/JumpIff.lean (kernel; patch merge-train/incoming/41677-jump-iff.patch): inv_step (safe lists stay safe except at
a jump 0 :: e :: (x+1) :: rest, e even) and halts_iff_jump (halts iff the orbit reaches a jump whose remnant list
x :: rest fails ScanOK: x = 1; x = 0 after an empty block/front; x odd with a 1 or no even block before the next even
block). Decides nothing; the open question is now only about the jumps.
