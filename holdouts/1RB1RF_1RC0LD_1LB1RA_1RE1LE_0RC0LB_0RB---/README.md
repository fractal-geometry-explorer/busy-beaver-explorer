# 1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---

bbchallenge id 65352. A BB(6) holdout, group G10 (one side of the tape grows like the square root of the step count, the other more slowly). Analysed by hand from the generated folder.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RF |
| B | 1RC | 0LD |
| C | 1LB | 1RA |
| D | 1RE | 1LE |
| E | 0RC | 0LB |
| F | 0RB | --- |

## What it does

**The tape is a run of 1s written in two encodings.** A sweep to the right turns each triple `100` (or `001`, `010`,
by its phase) into `111`; a sweep to the left turns `111` back into `001` (or `100`, `010`). Read at the right end,
the tape is a few blocks of 1s separated by single 0s.

**A marker zig-zags to the end.** Most of the time the head bounces between the right end and one 0, the marker.
Read at the right-end turns:

```
step 1,220,413   1 0 1^1678 0 1^9 B>1 1
step 1,220,437   1 0 1^1682 0 1^5 D>1 0
step 1,220,455   1 0 1^1686 0 1^3 B>1 1
step 1,220,467   1 0 1^1690 D>0 0          the marker has reached the end
```

As a rule on the gap g from the marker to the head:

```
X 0 1^g B>1 1   ->   X 1^4 0 1^(g-4) D>1 0
X 0 1^g D>1 0   ->   X 1^4 0 1^(g-2) B>1 1
```

The marker gains 3 cells on the end per bounce, and the end moves 1 cell per bounce.

**Each pass multiplies the width by about 4/3.** A marker launched g cells from the end catches it after about g/3
bounces, by which time the end has moved g/3 cells: the pass ends with the tape g/3 cells wider (checked on every
single-marker pass to 1.6·10^10 steps, up to a few cells). New markers start near the left end, so g ≈ W and
W → ≈ 4W/3. Widths at the ends of passes: 706, 945, 1266, 1694, 2258, 2993, 3971, 5301, 7069, 9410, 12506, 16503,
21553, 28137, 36714, 47058, 60838, 81101, 108115, 144158, 192218. Steps grow like 0.42·W², so the right side grows
like sqrt(steps) and the number of passes like log(steps).

**A prefix at the left end decides the next marker.** When a marker arrives, the head sweeps to the left end, changes
a few cells and launches the next marker. The cells left of it form a short prefix with few shapes (`1 0`,
`1 0 1^39 0`, `1^73 0`, `1^73 0 1^2355 0`, ...); sometimes an old marker stays behind and the next pass starts
further right, giving W' = (4W − P)/3 with P the prefix length. The shape depends on W mod 3, since the leftward sweep
converts in triples counted from the right end.

## Halting

The only halting transition is F1, reached as `A>1 1` (A reads 1, F reads the next cell, also 1). In a sweep in the
expected phase A always meets a 0 there; halting needs a rightward sweep to meet triples out of phase. The pass map
is Collatz-like (×4/3 with a residue-dependent correction and a finite-state prefix), and whether its residues ever
produce the mismatch is open.

## What is proved

- `lean/Blank.lean` (generated): the halting configurations; no halt in 10^4 steps (kernel) and 10^7 (`native_decide`).
- `lean/Rules.lean` (from `py/rules.py`, kernel): the six shift rules of the two sweeps, and the D-type bounce of the
  zig-zag, `L 0 1 1 (111)^(m+1) D>1 0^∞ → L 1111 0 11 (111)^m 1 B>1 1 0^∞`, for every m and L.
- `lean/Pass.lean` (pieces from `py/pass.py`, induction by hand, kernel): the whole zig-zag of a marker, for every gap
  and every tape left of the marker. Written with the head in B on the last 1 of the tape (`L` is the tape left of the
  marker, `w8` = `1^8`):
  - `z_two`: `L 0 (111)^(m+2) B>1 0^∞ → L 1^8 0 (111)^m B>1 0^∞` (two bounces: the marker moves 8 cells, the gap
    drops by 6, the tape grows by 2);
  - `z_pass j`: by induction, `L 0 (111)^(m+2j) B>1 0^∞ → L 1^(8j) 0 (111)^m B>1 0^∞`;
  - `pass_c e j L`: a marker launched with gap `3(e+2j+1)+1` (head in C just right of the end) runs to
    `L 1^4 1^(8j) 0 (111)^e B>1 0^∞`;
  - `pass_l0 e j`, `pass_l2 e j`: the launch from the left end with no marker and width `3(e+2j+3)` or `3(e+2j+3)+2`,
    run to the same form with the prefix `1 0 1 1` or `1 0 1^6`.

  So the zig-zag part of a pass is exact: gap `3(e+2j+1)+1` goes to `3e`, the tape grows by `2j` cells. The end of
  the pass (gap below 6, the head turning into the left sweep), the left-end turn with a prefix, and launches with a
  marker at gap ≡ 0 or 2 (mod 3) are not proved: there the symbolic run reaches the cells left of the marker, so each
  case depends on the prefix.
- `lean/Stage.lean`, `lean/Ladder.lean`: the exact map from stage to stage, for every prefix, and a condition under which the
  machine never halts (last section).
- Computed (`c/passes.c`): no halt in 2·10^10 steps.

Heuristic: that the prefix shapes stay on the ladder of the last section.

## For later

- (Done, 24 December 2026, `lean/Stage.lean`.) Prove the end of a pass for each residue of the final gap, and the launches with a marker for gap ≡ 0, 2 (mod 3)
  for each prefix shape (`py/pass.py` gives `TouchContext` for these: the head reaches the prefix).
- (Done as a map on (rung, main block), last section; the closed set of cases does not exist, the ladder is infinite as far as computed.) Write the left-end turn for each prefix shape and each residue of W mod 3, and so the exact pass map
  (W, prefix) → (W', prefix'). Iterating that map (in Python, exactly) would reach far beyond 10^10 steps and would
  say whether the residues are equidistributed; a closed finite set of (prefix, residue) cases with no halting
  case would prove nonhalting, a halting case reachable from the run would give the halt.
- Compare with the bbchallenge "4/3" Cryptids (Antihydra is a 3/2 map of the same kind).

## Reproduce

```sh
python3 holdouts/1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---/py/rules.py > /tmp/R.lean   # = lean/Rules.lean
(cd holdouts/1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB--- && python3 py/pass.py) > /tmp/P.lean   # pieces of lean/Pass.lean
gcc -O2 -o passes holdouts/1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---/c/passes.c
python3 holdouts/1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---/py/stage.py pieces > /tmp/S.lean   # = lean/StagePieces.lean
python3 holdouts/1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---/py/stage.py safe   # the length condition, 30,000 stages (1 second)
./passes 20000000000            # every launch of a marker: width, gap, prefix (about 4 minutes)
```

## Pages

- [`pages/holdouts/1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---/explainer.html`](../../pages/holdouts/1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---/explainer.html)
- [`pages/holdouts/1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---/proof-status.html`](../../pages/holdouts/1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---/lean/check.sh
```

## Sweep transducers (23 December 2026)

The run as two sweep transducers, as for `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---`: one move reads one cell ahead
with a window of at most two cells behind. From blank tape 15 (direction, state, window) triples occur, with 28
moves. **Lean, kernel** (`lean/Sweeps.lean`, `halts_iff`, generated by `tools/sweep-transducer/sweeps.py`): the
machine halts from blank tape if and only if the frame map reaches a right sweep in state F onto a 1. **Trusted**: the run-length form of the
transducers agrees with direct simulation after every move to 3 * 10^6 steps (`sweeps.py MACHINE check 3000000`);
108,666 turns in 10^9 steps. This restates the halting question; it does not decide it.

## The exact map: a ladder of prefixes (24 December 2026)

`py/ladder.py`. This table is shared, up to renaming and mirror, by three holdouts: this machine, `1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---` (this
table started in state C) and `1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---` (started in state D). Everything below holds for all three.

**The tape as a list.** Whenever the head is in state C on the first cell right of all 1s, the tape is a list of blocks
of 1s separated by single 0s. Call such an event a *stage* when the last block is 0 or 3, and write the list as
`P, M, e`: a prefix P, the main block M, the last block e. The prefixes are the *rungs* of one fixed ladder

    P_0 = (), P_1 = (1), P_2 = (1, 39), P_3 = (73), P_4 = (138), P_5 = (578), P_6 = (1, 1379), P_7 = (1, 39, 1795),
    P_8 = (73, 2355), P_9 = (1, 39, 5683), P_10 = (73, 7539), P_11 = (1, 39, 17971), P_12 = (42563), ...

and from one stage to the next, with one constant C_i per rung (6, -38, -34, -78, -566, -1058, -594, -782, -4378, ...):

| M mod 3 | rung | main block |
|---|---|---|
| 0 | P_i without its last block L (again a rung) | 4M/3 + L + 5 (L = 0 on rung 0) |
| 1 | P_(i+1) | (4M - 1)/3 + C_i |
| 2 | P_(i+1) | (4M - 5)/3 + C_i |

The last block e does not influence P or M. So the run is a walk: two thirds of the remainders climb one rung, one third
drops to the rung on which the current one was built.

- **Checked** (trusted computation; written when the map was fitted; the next section proves it). The list simulator agrees with a
  cell-by-cell simulator on 17,841 events from random lists (`check`). The map has no exception on rungs 0 to 1,499 for
  every remainder of M mod 18, M of 2,500 digits, both values of e (54,000 stages, `map 1500`), and none on the
  240,000 stages of each of the three runs from blank tape until M has 30,000 digits (`orbit A 30000`, also C and D).
  No halt occurs there.
- **Where the map holds, and where a halt can be** (trusted computation, rungs 0 to 8). Every M below 6(|P_i| + 1) was
  run: the map fails exactly for small M, up to about -3 C_i/4, that is as long as the formula does not give a clearly
  positive new main block (`small 9`). Halts exist, all in that region: (1), 2, 3; (73), 26, 3; (73, 2355), 785, 3 and
  (73, 2355), 1862, 3. So the run can only halt after climbing to a prefix about as long as the main block.
- **The ladder itself** does not halt in 53,529 rungs, up to blocks of 10^19,997 cells; the sizes grow by a factor of
  about 2.36 per rung, and every rung without its last block is an earlier rung (`climb 20000`).
- **Two of the three runs merge.** From its stage 9 on, the run of this machine has the same prefix and the same main
  block as the run of `1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---` from its stage 10 on (prefix (1), M = 167), for all 59,991 stages
  compared; only the last block differs, 0 against 3, at every stage (`merge 60000`). That is why no configuration of one
  run occurs in the other (Related machines, below). As long as the map holds, the two machines have the same fate; they
  could differ only at a stage where the main block is too short for the map. The run started in state C meets the
  other one in 5 early stages and then separates.

**What this says about halting** (heuristic). A halt needs a climb to rung i with 2.36^i of the order of M. With M beyond
10^30,000 and the runs so far never above rung 38, that is about 80,000 climbs nearly without a drop; if the remainders
of M behave like random digits the chance is about (2/3)^80,000, below 10^-14,000, and M grows by 4/3 per stage, so later
chances add little. A proof of non-halting would need a bound on runs of non-zero remainders along a 4/3 map, which is an
open kind of question.

## The map proved: one stage for every prefix (24 December 2026)

`lean/Stage.lean` (with the generated pieces `lean/StagePieces.lean`) and `lean/Ladder.lean`; `py/stage.py` writes the generated
parts. A stage is `X 0 1^M 0 1^e C> 0^∞` with e = 0 or 3; the prefix X may be any tape at all.

**Why the prefix does not see M.** Between two sweeps over the main block the head visits the prefix. A visit (`Visit X c Y r`)
uses exactly c triples of the main block, turns X into Y and leaves r new 1s; the cells beyond the c triples are never read.
At the right end seven forms occur. In all of them the length n of the main block goes up by 1 mod 3 and one quantity
S = 4n + 3φ (φ = 0, 4 or 8, a number attached to the form) goes up by exactly 4. So neither the visits nor their number depend on
the form, and the next main block is S/3 + 1 plus the last block of the prefix.

**Proved in Lean, kernel only:**

- `climb_run`: the chain of visits that starts at X (`Climb X ρ Y K g l`, an object about X and ρ = M mod 3 alone) is what the
  machine does for every M ≥ K, for each of the seven forms.
- `stage_run`: if that chain ends in Q 0 1^a, the next stage is (Q, M') with 3M' + l = 4M + 15 + 3a + g.
- `stage_drop`: for M = 0 mod 3, M ≥ 12: `X 0 1^L 0 1^M` goes to `X 0 1^(4M/3 + L + 5)`, for every X and L.
- `not_halts_of_safe`: take a ladder (each rung reached from the one before by its chain, each rung without its last block
  again a rung). If at every stage M is at least the length K that the chain of the present rung needs (`Ladder.Safe`; 12 for a drop),
  the machine never halts from there.
- `not_halts_blank`: the same from blank tape, which is at rung 1, M = 27 after 387 steps (`blank_start`).
- `not_halts_two`: this machine and `1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---` both reach rung 1 with M = 167 (after 12,021 and 20,026 steps; the second run
  by `native_decide`). One and the same condition then says that neither halts. `not_halts_sister1` is the statement for
  `1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---`, from rung 0 with M = 1034 (after 718,109 steps, `native_decide`).
- `rung0` to `rung4` (kernel), `rung5` to `rung7` (`native_decide`): the chains of the first eight rungs, with K = 20, 61, 58, 83,
  465, 826, 470, 611 and the constants C_i of the table above.

**Computed:** the condition holds at 30,000 stages of each of the three runs, by the map (`stage.py safe`; the K of rungs above 7
is an estimate with a margin, -3 C_i/4 + 200). The closest it comes is M = 2.25 K, at the first stage of this machine's run.

**What is still open.** Two things, both hypotheses of the theorems: that the ladder goes on forever (no visit of any rung
halts, and a rung without its last block is a rung; 53,529 rungs computed), and that M stays above K. The second is about how
long the remainders of a 4/3 map can avoid 0 mod 3, and no method for that is known. This is a reduction, not a decision.

## The whole table is a stack of 4/3 counters (25 December 2026)

`lean/Nest.lean` (with the generated pieces `lean/NestPieces.lean`) and `lean/Rungs.lean`; `py/nest43.py` writes the pieces, tests the rules
against the table and runs them.

**The model.** A prefix is a list of blocks: `w([])` is blank and `w(a :: L) = 1^a 0 w(L)`, read leftwards. When the head goes into the first block, it
treats this block as it treats the main block, with the triples `010` just left of the main block on the other side. So right of
the head stands a stack of levels: a junction (`1 1 0`, `1 0` or `0`), a number of triples, then the next level, and at last the right end of the tape.

**Proved in Lean for all lengths** (`rule_ok`; kernel, axioms propext and Quot.sound). In a level, with `1^n 0 1^a 0 w(L)` left of the head, every trip
moves the junction on by one form, and one of the three steps uses a triple:

| n | what happens |
|---|---|
| n = 1 mod 3 | n + 1 |
| n = 2 mod 3 | the head goes into the block a: a new level with (n + 1)/3 triples |
| n = 0 mod 3, n > 0 | n - 3, and a + 4: this is the 4/3 |
| n = 0 | by the junction: the level ends with the blocks a + 1, or 2 and a + 1, in the prefix, or the head stays in the block with n = a + 4 |

When a level ends, its triples become 1s of the level behind. The main block follows `idle_run`, `to_door` and `last_run`.

- `not_halts_blank_rules`, `not_halts_sister1_rules`, `not_halts_sister2_rules`: if the rules always have an answer, the machine never halts, for the
  three holdouts with this table. The rules have no answer only when a level has no triple left where one is needed, or when the main block is
  shorter than 12. The first of the two open hypotheses above, that the ladder goes on forever, is no longer needed: inside the rules
  no visit halts.
- `loop`: nine 1s of a block become twelve of the next one, for one triple. `block_nine`, `block_three`, `block_six`: what a first block divisible by 3
  becomes, for all lengths.

**Computed.** 5,000 random prefixes agree with the table (`nest43.py check`). In 4,164 more a level ran out of triples; there the rules say nothing, and the
table halts on 249 of them. So a halt during a visit was seen only after a level had run out. The three runs follow the rules for 30,000 stages each
without that happening (`nest43.py run`, two seconds), with at least 5.3 times the triples used in every visit; the first 1,500 stages of each agree
with `ladder.py`.

**Many stages at once: no halt in 10^100,000,000 steps, for all three machines** (28 December 2026, `lean/Walk.lean`, `lean/WalkRun.lean`, `WalkRun1.lean`, `WalkRun2.lean`). From stage to stage the main block goes from M to
4M/3 and a constant, and the prefix climbs or drops one rung. Both depend only on M modulo 3 and on the rung. So the last base-3 digits of M decide many stages, whatever
its other digits are, and `tools/lean/TM/RadixWalk.lean` makes them at once. The first 81 rungs are computed by the proved rules and kept in a table that Lean checks (`good`).
The main block then gets longer than 10^100,000,000 cells, which takes at least about as many steps. Compiled evaluation (`native_decide`, 13 minutes a machine, `lean/check_walk.sh`).

**No halt in 10^103,000 steps, for all three machines** (27 December 2026, `lean/NestFast.lean`; `lean/NestLong.lean`, `NestLong1.lean`, `NestLong2.lean`).
`fast` takes a whole row of trips through a block at once (`row`: q triples take 9q 1s from a block and put 12q on the next, for every junction).
The steps are not counted: a block of n 1s next to the head cannot be written in fewer than about n steps (`main_steps`), and the main block
gets longer than 10^103,000 cells. No level runs out on the way. Compiled evaluation (`native_decide`, about three minutes a machine,
`lean/check_nest_long.sh`); the kernel alone checks 10^235 steps for this machine. This is a bounded run and does not show that no level ever runs out.

**What is still open.** That no level ever runs out, which is a question about remainders under a 4/3 map. The same structure holds for the 3/2 table of
`1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---`.

## Running out of triples is not a halt (28 December 2026)

`py/runout.py`; trusted computation. The question was whether a certificate on sizes, such as the sums of squares of busycoq's FIBv8
proofs, could show that no level ever runs out. For this table it could not, and "no level runs out" is more than the machine needs.

- **Tapes like the real ones do run out.** From a single block `1^M`, a run that never meets a remainder 0 mod 3 climbs until its
  prefix is as long as its main block, and then a level runs out. A search of all M below 2^34 found 350 such blocks, up to
  17 billion; each runs out by the rules of `nest43.py`. One of them, M = 8,003,990, is 1% shorter than the
  block 8,085,642 of a real stage. So no bound on sizes with 1% of slack at this length separates the real run from tapes that run
  out. `runout.py blocks` repeats this below 2^18 (178 blocks). That there are such blocks of every length is expected, not proved.
- **What happens then.** Followed for 400 stages, none of the 350 halts. On rungs 1 to 9, for every M where the map fails (`back`), the
  next prefix is a rung again (7,907 tapes) or a rung with one more block (2,172 tapes), never anything else. The run then came back to a rung within
  60 stages, except for two tapes with M = 8 that halt. When M is short it acts as the right end of the last block of the prefix,
  so the smaller counter goes on where it stood.
- **Halts are single values.** On rungs 1 to 9 only four pairs (M, e) halt at the next stage: rung 1 with M = 2, rung 3 with 26, rung 8 with 785
  and 1862, all with e = 3. On higher rungs they lie next to the places where the answer jumps from one rung to another (`halts`).
- **No rule on remainders keeps the run away from them.** Rung 40 with M = 7,776,144,128,183 halts and has two stages before it, starting on
  rung 38; on rung 70 a halt with three stages before it was found. A search back from the 33 halting pairs found up to rung 87 did not reach a single block.

So a halt needs two accidents: a climb long enough to run out, and then one exact length. The estimate above counts only the first
one, so it is an upper estimate. Nothing here proves that the second never happens.

```sh
cd holdouts/1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---
python3 py/runout.py blocks; python3 py/runout.py back; python3 py/runout.py halts     # 15 seconds together
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---`](../1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---/README.md): rename A→C, B→B, C→A, D→D, E→E, F→F and exchange left and right; it is this table started in state C, in a mirror
- [`1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---`](../1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---/README.md): rename A→E, B→D, C→C, D→A, E→B, F→F; it is this table started in state D

<!-- end of related machines -->
