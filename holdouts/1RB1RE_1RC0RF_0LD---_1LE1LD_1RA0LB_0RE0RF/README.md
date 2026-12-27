# 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF

bbchallenge id 50436, group G10 (one side grows like √t, the other like a smaller power). Family: **bouncer with a sorted list of blocks 1^(6j+1)**. Halting from blank tape: **open**. It is the table of DeepMind's halting proof in busycoq PR 93 with the halt moved (see *PR 93's engine* below).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RE |
| B | 1RC | 0RF |
| C | 0LD | --- |
| D | 1LE | 1LD |
| E | 1RA | 0LB |
| F | 0RE | 0RF |

## What it does

Left of the start: `(110 10 10 10)` repeated, a √t bouncer (proved shift rules). Right of it, on the slow side (394 cells after 10^9 steps), a list of blocks of 1s separated by `00` whose settled lengths are 6j + 1, sorted, with 6j + 5 blocks at group boundaries, e.g. at step 945,073,674: `41 : 43 : 43 : 43 : 43 : 43 : 43 : 43 : 43 : 43 : 7 : 1 : 47 : 49 : 49 : 11 : 1 : 53 : 55 : 59 : 5 : 1 : 1 : 3 : 1` (run lengths, `:` = 00).

The first records coincide with those of 1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RD--- (same block lists, different step counts: the two machines share the mechanism with different costs per pass); after a while the two runs diverge but keep the same structure.

## Halting

C reading 1 halts. The 5-cell closed language allows that with `11100`/`11111` on the left and any right window starting with 1.

Closed tape language with 5-cell windows (`python3 -m bbtools.ctl M 5`, trusted Python check): a halt (C reading 1) needs `11100` or `11111` to the left; any right side starting with 1.

## What is proved

- `lean/Blank.lean` (generated): the halting configurations (`step_none_iff`); no halt in 10,000 steps (kernel) and 10^7 steps (`native_decide`).
- `lean/Detour.lean`, `lean/PR93Rules.lean`: the detour and 44 macro rules of PR 93's engine for this machine (see *PR 93's engine*).
- `lean/HaltRoute.lean`: the four steps before any halt are forced; a halt needs E moving right onto `0 0 0 1` (`pre_halt`, `pre_halt_from`).
- `lean/Sweeps.lean`: 8 shift rules, kernel-checked: A crosses `110101010` rightward writing `001111111`, D crosses it leftward writing `111011101` (eight proved rules over its rotations) (`sweep_rA_110101010`, `sweep_rB_110101010`, `sweep_lD_110101010_1`, `sweep_rA_101010110`, `sweep_lE_101010110_1`, `sweep_rA_011010101`, `sweep_lD_011010101_0`, `sweep_rE_011010101`). Found by trying every state and direction on one copy of each background word with `bbtools.symtm` (`_one_copy_right`, `_one_copy_left`), then `symtm.prove`.

Everything else here is observation of the run (heuristic) or a trusted computation, as marked in `status.json`. Nothing proved here decides halting.

## Evidence and how to reproduce

```sh
./tmrun 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF 1000000000 records 100000      # tapes at each new cell
./tokrun 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF 1000000000 a=10,b=110 L 100000 # the tape as words at the left end (R for the right)
python3 -m bbtools.ctl 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF 5                # (from tools/py) the closed language and its halts
```

## For later

As for the twin: the rule of one wall visit on the block list.

## First look

Growth class **power/sqrt** (left: sqrt, exponent 0.506; right: power,
exponent 0.15). After 1,000,000,000 steps: 32,838 cells visited (23,688 left of the
start, 394 right), 25,123 ones.

- left, step 939,617,740: `B>0 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 1^2 0 `
- left, step 991,180,601: `E>0 1^2 0 1 0^2 1^2 0 1^2 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1^2 0 1 0 1 0 1 0 1^2 0 1 0 1 `
- right, step 759,411,477: `1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 `
- right, step 945,073,674: `1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 1 0^2 `

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 8.29x10^13 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 1.01x10^10 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 7,944 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF 400
```

## PR 93's engine (22 November 2026)

**The table is PR 93's, with the halt moved.** Mirrored and with the states renamed (A→C, B→D, C→E, D→A, E→B, F→F) this
machine is `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF` started in C. DeepMind's busycoq PR 93 proves that
1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RD--- halts by running a verified fast engine on its source table
T3 = `1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0LB---`, started in C as well. The two tables differ in two places:

- T3's E and F have the same row (`0LB0LF`) except F1, where T3 halts. Here they are one state F, so where T3 halts
  this machine does what T3's E1 does (`0LF`) and goes on. Call T3 with F1 := 0LF the table W.
- T3's D0 is `1RA`. Here D0 = `1LE` and E0 = `0RA`: when the cell beyond holds 0, the three steps end exactly where
  T3's one step ends (A reads the 1 just written and moves on with `1RA`); when it holds 1, E1 halts. This is the only
  halt.

So this machine halts iff W's run from C ever has D reading 0 next to a 1 (in this machine's own orientation: B reading 0
with a 1 to its right). `lean/Detour.lean` proves the two cases (`detour`, `detour_halt`), kernel.

**Every rule of PR 93's engine is a rule of this machine.** `lean/PR93Rules.lean` (generated by `py/pr93rules.py`,
kernel) proves 44 theorems: PR 93's 21 basic macro rules (`rule_right`, `rule_left`, …, `rule_pairR`), the 5 rules at the
blank end (`rule_zeroL_*`), the 8 rules of the `DefWord` words (`def_*`) and the two fast right sweeps
(`rule_mr_a0_*`), each in this machine's orientation, for every count and every tape around (some split into the cases
count = 0 and count ≥ 1). They hold because none of their runs meets the detour's halting case; `py/rulecheck.py`
checks the same for the engine's shift scans (`scanR`, `scanB`, `scanC`, …) and for each rule with small counts. So a
fast step of the engine never hides a halt: a halt can only come in one of its raw single steps.

**The run (trusted).** `engine/build.sh` extracts PR 93's engine to OCaml with only the source table changed to W (the
engine's rules are rules of T3 that never reach F1, so they are rules of W). `engine/watch` runs it from C and tests at
every fast-step boundary whether the next steps reach the halting pattern (it looks ahead through B and C, so it can
over-report but not miss one):

- no halt in the first 7,889,000 fast steps, at the end of which the tape holds about 2^2764 cells;
- at fast step 2,452,241, on a tape of about 2^1400 cells, W is in F reading 1 (`engine/f1`): the configuration where
  PR 93's machine halts. This machine goes on there;
- `engine/validate` agrees with direct simulation of W through fast step 1,331 (3·10^11 steps), and in its first
  3.6·10^9 steps all 453,682,544 steps of D reading 0 have 0 next to them;
- in samples every 1,000th fast step, the longest run of 0s between two 1s is 2. Runs of three or more 0s occur only
  for a few steps in the engine's raw stretches at irregular events (e.g. fast steps 27,454 to 27,893), and so far never
  with the 1 beyond them that the halt needs.

This is not a proof either way: PR 93's soundness proof is for T3, and the run would have to go on forever. What would
decide the machine is an argument that the raw stretches never line up three 0s and a 1 in front of B.

## The raw steps, classified (22 November 2026)

PR 93's macro rules never take the halting route (`lean/PR93Rules.lean`, `py/rulecheck.py`), so a halt could only
come in one of the engine's unbatched steps. `engine/rawlog.ml` logs every one of them, groups consecutive ones into
*stretches*, and records the cells around each step that reads 0 on the way to the halt.

**The route into the halt** (`lean/HaltRoute.lean`, kernel). Walking back through this machine's table, the four steps
before any halt are forced: C reads 1, so B read 0 with a 1 beyond; B came from A0 (E1 would leave a 0 under C), so A
read 0; A came from E0, so E read `0 0 0 1` (`pre_halt`); and E came from A1 or F0, moving right (D0 writes a 1 beside
it) (`pre_halt_from`). So a halt needs three blank cells and then a 1 in front of E moving right. In the engine's
table W (mirrored, with the detour folded into D0 = `1RA`) this is B moving left onto 0 with `0 0 1` beyond it, then C
reading 0, then D reading 0 with a 1 beside it.

**The run (trusted).** From blank tape through fast step 30,442,000 (and, from the 30.4M checkpoint, on to 47,000,000)
the engine makes 65 raw stretches in the first run, every one of nine shapes (letters are W's, `>`/`<` the side the head
reads, the digit the cell read; `^n` a run of n equal steps):

| shape | times to 30.4M | steps |
|---|---|---|
| S0 | 1 (the start) | `C>0 D<0 A>1 A>0 B>0 C<1` |
| S1 | 16 | MR → `B>1 D>0 A>0^2 B>1 D>0 A>1^n A>0 B>0 C<1 B<1` → ML |
| S2 | 10 | ML → `D>1 E<0 B<1 D>0 A>0 B>1 D>1 E<0 B<1 D>0 A>0 B>0 C<1 B<1` → ML |
| S3 | 1 | MR → `B>1 D>0 A>0^3 B>1 D>1 E<0 B<1 D>0 A>0 B>0 C<1 B<1` → ML |
| S4 | 16 | ML → `D>1 E<0 B<1 D>0 A>0^2 B>1 D>1 E<0 B<1 D>0 A>0 B>0 C<1 B<1` → ML |
| S5 | 9 | ML → `C<0 D<1 E<1 F<1 F<0 B<1 D>0 A>0 B>0 C<1 B<1` → ML |
| S6 | 9 | MR → `B>1 D>0 A>0 B>1 D>0 A>1^n A>0 B>0 C<1 B<1` → ML |
| S7 | 1 | MR → `B>1 D>0 A>0^2 B>1 D>0 A>1 A>0 B>0 C<1 B<1` → ML |
| S8 | 2 | MR → `B>1 D>0 A>0 B>1 D>1 E<0 B<1 D>0 A>0 B>0 C<1 B<1` → ML |

(`A>0^k` is the engine's A0 shift scan, checked by `py/rulecheck.py`.) They come in clusters (at the two starts inspected, fast steps 27,452 and 300,971, the
engine's left side is a few words, then blank): S1 or S6 carries A rightward across a long block of 1s, one cell at a time (n = 419, 4,763, 7,213, …, 23,918: a
block the engine does not batch, which then sits on the left side), and S2/S4 turn the head back. The run from the
checkpoint shows no shape outside this list.

**Why none of them can halt.**

- Every D step that reads 0 in a raw stretch (119 of them to 30.4M) comes right after B reads 1, and B1 = `0RD` writes a
  0 on the cell beside D. That is the cell the halt needs to hold a 1, so these steps are safe whatever the tape holds.
- Every B step that reads 0 moving right (`B>0`) comes right after A0 = `1RB`, which leaves a 1 beside it, so C reads 1
  and turns back (`C<1`).
- The only raw step on the leftward route is S5's `C<0`, the event where PR 93's own machine halts (`F<1` a few steps
  later, its F1). It occurs 9 times to 30.4M (fast steps 2,452,238, 5,048,935, 5,433,032, …, 26,817,344), always with
  the same cells beyond it, `1 1 1 0`: the cell after the two 0s is a 1, so D reads 1 and the route stops one 0 short.
  In this machine's orientation: E moving right meets `0 0 1`, where a halt needs `0 0 0 1`.

So no raw step through 47,000,000 fast steps comes near a halt except the F1 event, which misses it by one cell every
time. What is left to prove is that the F1 event always has the same left-end context (`1 1 1 0` beyond its `0`) and
that no new raw shape appears: both are statements about the few words next to the cell read during these clusters, not
about the D-list, so they may be reachable with the cluster structure above. This is a classification of one long run,
not a proof.

```sh
sh engine/build.sh /path/to/busycoq && ulimit -s unlimited && engine/out/rawlog C 30442000 - ck.bin   # prints NEW/STRETCH lines and a summary
```

## The left-end clusters (9 December 2026)

**Where the raw stretches happen.** Every raw stretch of the engine (all nine shapes above) happens while the head is
at the far left end of the engine's tape (W's orientation), and the left side there is short: a few words with large
counts. At the start of a cluster it reads, from the head outward, `Y [10]^2 [11]^m`, with Y one of `PL1`,
`DEF(a,3)` or `S1 DEF(a,0)` (m = 5 or a large count; in the runs from starts B and D also `Y S1 [10]^2 [111]^N [11]^1`).
A cluster is then:

1. S1 (or S6 when Y = `S1 DEF(a,0)`): A carries across a block of n ones from the right side, which lands on the left
   with a fixed **scar** under it: `[1]^n 0 1 1101 1 0 1 Y` (S6 leaves `[1]^n 0 11 0 1 Y`);
2. S2 or S4 turns the head back, then a dozen or so macro steps eat the block of ones three at a time;
3. what happens when the head gets back down to the scar depends only on **n mod 3**:
   - n ≡ 0: the block ends exactly and the head turns before the scar (no leftward 0-read);
   - n ≡ 2: one 0 is left above the scar and B arrives on `0 | 0 1 1101 ...`: this is S5, the F1 event, C reads 0 and
     then D reads the scar's 1;
   - n ≡ 1: the macro rules first rewrite the scar to `1 0 0 1 1 0 1`, and B arrives on `0 | 0 1 1 0 ...`: B and C read
     0, D reads 1.

   Both returns stop exactly one 0 short of the halt (a halt needs three 0s and then a 1 in front of B).

Seen in all four starts of W (this machine is start C; `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF` is start A,
`1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF` start B, `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF` start D). For example,
from start C the clusters at fast steps 27,453, 300,696, 906,141 and 3,357,415 have n = 420, 18, 4,764, 12 (all ≡ 0),
and the four S5 events to 5.5M fast steps (2,452,238, 5,048,935, 5,433,032, 5,449,387) have n = 7,214, 10,832, 8, 11,456
(all ≡ 2). The first n ≡ 1 cluster is from start B at fast step 2,301,211 (n = 6,712). (Trusted runs: `engine/rs4.ml`,
the longrun jobs `pr93W-{A,B,C,D}-rawclusters` in the project files.)

Across all four starts, the leftward 0-reads on the halt route (B, C or D moving left onto a 0) seen so far have only
these contexts, cells beyond the read one listed outward: `C< 0 | 1110…` (S5), `B< 0 | 0110…` and `C< 0 | 1101…`
(n ≡ 1), and the blank-tape start (`0000…`). None has the `0 0 1` / `0 1` a halt needs.

**Perturbation test (trusted).** `engine/exp3.ml` takes the engine state just after S1 and replaces n by other
values, optionally also deleting the first d digits of the right side's counter, and runs 300 to 400 fast steps
(the whole cluster) testing at every fast step whether the next steps can reach the halt:

- at start C, fast 5,433,004 (Y = `PL1`): n = 0..40, no danger; the residue mod 3 alone fixes which of the three
  endings happens;
- at start B, fast 2,307,932 (Y = `DEF(3362,3)`): n = 0..30 and 6,710..6,714, and n = 0..11 with d = 1, 2, 3, 4, 5, 6,
  8, 10 (132 runs): no danger in any; the only near misses are the two contexts above (for d = 3 and 4 an n ≡ 0
  block also ends in the S5 shape).

So the miss by one cell is not luck of the particular counts: the scar is written by the raw stretch itself and the
cell above it is set by n mod 3, for every n and every right side tried.

**Proved (kernel, `lean/NearMiss.lean`).** In this machine's own orientation, for every tape around: the S5 return
(`f1_event_scar`, 20 steps) and the n ≡ 1 return (`mod3_one_scar`, 22 steps) both run through the scar without
halting (E reads `0 0`, then B reads the scar's 1), and a halt at the scar would need two blank cells above it
(`scar_halt_needs_two_zeros`).

**What is still open.** That every raw stretch is part of such a cluster, i.e. that the engine never leaves its
macro rules anywhere else and the left end always has one of the forms above. Both are statements about the left end
of the tape only (a handful of words), but they depend on how the right side's counter feeds blocks of ones to the
left end, which is not described by any rule yet. This is a classification of the runs and a perturbation test, not
a proof.

**The six other tables of this family are not runs of W.** The variants of the four tables with another F1
(`0RE1LC`, `0RE1RF`, `0RA1LD`, `0RA1RF`, `0RD1RF`, `0LB1LF`) change the step that W uses for T3's E1, which every
start of W takes within its first 462 steps (370 here); their runs part from W's right away and PR 93's engine says nothing about them.

## Coverage of the macro rules (14 December 2026)

Item 5 of the 14 December list asked to show that PR 93's 44 proved rules cover everything away from the left end,
so that the two Lean near-miss lemmas would decide the four starts of W. That did not work, and the attempts show why:
**coverage is not a local statement here.** Which right sides the head meets when it comes back to the left end is
decided by the whole D-list counter, so a coverage proof needs an invariant of that counter, which is most of a full
proof. Tools: `coverage/` (see its README). Everything below is computation, not proof.

**PR 93's own structure (from its lemmas).** In PR 93's frame each block `111` on the left side drives one *call* into
the right side: `loopL`, `loopJ`, `returnP_L` turn `CfgL ((10)^(1+b) (111)^k l) r` into `CfgL ((10)^(1+b) l) s` when
`calls k r s`, where `call r s` means `CfgR l r` reaches `CfgL l s` for every `l`. PR 93 proves calls only for a few
right-side shapes (D-powers, the blank end, collisions, defects 0 and 1); its engine computes the rest. So the left end
is a small program issuing calls, and what it sees at the left end is whatever the calls leave behind.

**Calls on small right sides (trusted).** `coverage/concall.py` runs `CfgR l r` concretely for all 2,800 right sides of
up to 4 words from {D0, ..., D4, `10`, `1`}: 2,646 return as `CfgL` (state B with a 1 beside it), 150 (those starting
with `10`) return in state C reading a 1, 4 return in F; none halts or runs past 200,000 steps.

**Regular invariants with the two sides independent: all fail.**

- Windows (bbtools.ctl) on the real machine: K = 5 and 6 close but allow the halt; K = 7 finds no closed set in 100 rounds (nor do K = 8, 9 for W).
- Macro level, sides as automata from the engine's word shapes (`macro.py`, `gcheck.py`): the shapes of starts B and C
  (3,000,000 fast steps each: 165 left shapes, 68 right shapes once word counts and D-runs are collapsed) are not closed
  under the rules (many of the 36 rules map some allowed side outside), and coverage leaves pairs such as `CfgR` with
  `r = 10 (11)...` and `CfgJ` with a blank or one-cell left side. Run abstractly from there, a spurious halt appears.
- Saturation from the engine's fast step 7 under the 36 rules (`sat.py`): without widening the automata grow about
  1.7 times per round and their pre-periods grow (they record exact counter values); widening by k-round Moore
  classes collapses a side to all words for k up to 10 and still grows for k = 14 and 20.
- Pushdown with one side exact (`pdsN.py`, blank end as the wall): with the left side exact and the right side as the
  35-state automaton of the right shapes, K = 5, one halt and 15 invariant breaks are reachable. `pdstrace.py` follows
  the shortest one: it is the real run of W from fast step 7 for 97 steps, then A pops a 1 where the real right side
  has blank tape. The automaton state after the cells the head pushed cannot tell "blank beyond" from "the list goes
  on", and from that leak the abstraction builds a 5-cell gap of 0s at the left end, which leads to the halt. With the
  right side exact and the left side as an automaton the same happens with the roles swapped (384 halts at K = 3).

Every independent-sides abstraction loses the same thing: the coupling between the left end and the counter's state
at the moment a call returns. The next step that could work is the one PR 93's engine already takes implicitly: a
grammar of the D-list (digit runs `DF`/`DB` with `10` separators) together with a *call lemma for every right side of
that grammar* (what `doCallsD` computes), proved once for symbolic digits. With that, the left end becomes a finite
problem and the near-miss lemmas finish it. That is a multi-day formalisation, not a coverage check.

## Calls into the D-list (15 December 2026)

Follow-up to the coverage section: what a call lemma for "every right side of the D-list grammar" would have to say. Scripts in `coverage/calls/` (`mkwcl.py` adds a logging hook to the extracted engine, `clog.ml` logs each call, `ret.py`, `exh.py`, `exh2.py`, `rnd.py` run calls concretely on the real machine `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF`).

* **What the engine's calls cover.** In the first 300,000 fast steps from start C there are 116,555 call attempts. The four proved call shapes (blank tail, collision `10 D0^k` with k at least 2, defect `10 D0 D_m`, defect `10 D1 ... D_m`) handle 74,282. The other 42,273 return no call and fall back to sweeping and raw stepping; their tails start `10` alone, `10 D0` at the end, `10 10 ...`, or `10 D_n` with n at least 2 (`coverage/calls/calls_C_300k_top30.txt`).
* **What the right sides look like.** In right-going macro mode the right side is D-lists separated by `10`, by `10^k`, and rarely by a lone `1`. Inside a D-list the digits reach about 900 and runs reach about 10<sup>12</sup>, in an irregular order, and the number of separators keeps growing (three by fast step 10<sup>6</sup>). The digits themselves are not a finite pattern; only the separators are.
* **Calls on D and 10 words always return.** From `l A> 0100 r` with r any word of at most 6 tokens from D0..D3 and `10` (19,531 words), the head comes back past the start in at most 847 steps, in state B (17,746) or C (1,785), with no halt. So a single call lemma over r in (D, 10)* is plausible. It is not closed on its own: 1,000 of the outputs contain a lone `1` token (for example `D 10 D 10 D` returns `D D 1 D`).
* **Lone 1s can halt.** With a lone `1` allowed as a token, 36 of the 55,987 words of at most 6 tokens halt, all with the factor `10 D0 1 10`. Longer random words find other halting factors (`D0 1 10 1`, `10 1 D1 10 1 10`, `10 10 1 10`). The real run does produce lone `1`s (right sides `1 D 10 D`, `D 1 D`, `10 D 1 D`), so the right-side language must restrict where a `1` may stand, and that restriction is set by how the left phases rebuild the front of the right side. The right side is not closed by itself.
* **Pushdown with the right side exact.** Keeping the right side as an exact stack and the left side abstract (window 3 plus the data grammar) gives 384 halts and 112 grammar breaks, all spurious from the abstraction; window 5 did not finish in 10 minutes.

* **The call is local only when `10` is followed by D0 or D1.** Word `P D_j 10 D_n X` (`loc2.py`): for n = 0 the call gives `P D_(j+1) D_(m+2) 10 ...` (PR 93's first defect lemma), for n = 1 it gives `P D_j D0 D0 D_(m+1) 10 ...` (the second), and the rest of the tape is untouched. For n at least 2 the head runs to the blank end, the output depends on n mod 3, and the whole tail is rewritten (`loc3.py`). The number of times the head crosses one cell grows with n (up to 96 in 20,000 random words, `cross.py`), so the call is not a finite-state transduction of the right side.
* **Why: a `10 D_n` starts a nested copy of the whole machine.** `nest.py` watches the cell just past `D_n` in `D2 10 D9 D1 D2 10 D3 D0 D4`. The 19 ones of `D9` are turned, three at a time, into the left-side words of the main run (`10`, `101`, `1011`, `01` ...), and each group drives one call into the tail, exactly as each `111` of the left side drives one call at the top level. The tail meanwhile goes `D1 D2 10 D3 D0 D4`, `D0 10 D2 10 D3 D0 D4`, `D0 D2 D4 10 D0 D4`, `D2 D5 D6 D0`, ..., `D4 D6 D0^7`, the same kind of evolution as the top-level right side, with new `10`s appearing along the way. So `10` acts as a left end for a nested run whose fuel is `D_n`.

So "a call lemma for every right side" is the whole problem again, one level down. The right side is a stack of nested runs, the separators are their left ends, and neither the nesting depth nor the tape length decreases from one call to the next (nested defect calls create new `10`s, and blank-end calls lengthen the tail). A proof along these lines needs a recursive model of the nested runs (what a run with fuel n does to a tail, as a function of the tail), proved by some induction that is not on length or depth. A fixed set of call rules plus a regular right-side grammar cannot work. This line is stopped here.

## In step with a machine of another table (27 December 2026)

This machine and [`1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE`](../1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE/README.md) have different tables, and their runs from blank tape stay in step: again and again the two
tapes are the same except for one extra cell next to one of the heads. Lean proves (`PairJ.in_step`, [`StepPairs.lean`](../1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/StepPairs.lean)) that
11 such positions follow one another for ever, whatever stands farther out on the tape, unless the cells next to the
heads show one of three events: the first makes one machine halt, the second the other, and after the third they can
part. So neither machine can halt before one of the three comes up. The events can be read off
one table: neither machine halts if every 0 that state C of [`1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA`](../1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/README.md)'s table reads is the start of `000` or `0110`
(`neither_halts`). **In the real runs an event does come up**, the third one, at a tape of about 2<sup>1400</sup> cells
(after 74,886,931 rules of that table's faster engine; an earlier run of 11,000,000 moves of the first engine had stopped short of it). Up to there the two machines
share one run; from there they can part, so their questions stay two questions.

**A proved bound.** [`CalmMachine.lean`](../1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/CalmMachine.lean) has a stricter copy of that table, which halts as soon as an event comes up. Every
rule of the macro engine holds for the copy too, with the same proofs, and `CalmPair.lean` proves that both machines of the
pair run on for as long as the copy does (the one of table W for a third as many steps). Lean's kernel runs the engine for
20,000 moves: this machine does not halt in its first 2<sup>25</sup> steps (`CalmRun.second_lasts`, no compiled code).

**How long both run (Lean).** [`Fast.lean`](../1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/Fast.lean) is a faster macro engine for that table, proved for every tape: a rule costs the same for every
block length, and calls to the far end skip the blocks between. Run on a copy of the table that halts at an event
([`CalmMachine.lean`](../1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/CalmMachine.lean), [`CalmPair.lean`](../1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/CalmPair.lean)), it gets to the event itself, and with that this machine **does not halt in its first 10<sup>420</sup> steps**
(`CalmLong.secondJ`, `native_decide`).

**Past the event (Lean).** At the event this machine goes on alone, but only over a run of ones; then it stands again as in one of the
near-equal positions, on a new tape for the other table. [`Partner.lean`](../1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/Partner.lean) writes that tape and lets the same engine go on, and proves that
every point of such a run belongs to this machine's own run. With 500,000,000 rules it is on a tape of 2<sup>3662</sup> cells, so this
machine **does not halt in its first 10<sup>1102</sup> steps** (`PartnerLong.longJ`, `native_decide`). In the first 100,000,000 rules the event
comes up after 74,886,931 rules (a count from a run, not a theorem).

The same holds for two more pairs of machines with these two tables; see
[EQUIVALENCES.md](../EQUIVALENCES.md#two-tables-in-step-three-pairs-of-open-machines-27-december-2026).

## Pages

- [`pages/holdouts/1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF/explainer.html`](../../pages/holdouts/1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF/explainer.html)
- [`pages/holdouts/1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF/proof-status.html`](../../pages/holdouts/1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF/lean/check.sh
holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/check_long.sh     # the long runs of the six machines, half an hour
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF`](../1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF/README.md): rename A→E, B→A, C→B, D→C, E→D, F→F; it is this table started in state B
- [`1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF`](../1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF/README.md): rename A→C, B→D, C→E, D→A, E→B, F→F and exchange left and right; it is this table started in state D, in a mirror
- [`1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF`](../1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF/README.md): rename A→B, B→C, C→D, D→E, E→A, F→F; it is this table started in state E

**Same tapes at another pace (observed, not proved).** Leave the states aside and compare only the tape and the place of the head. Then a large part of the first 10^7 configurations of this machine are configurations of the machines below, in the same order and up to the end of the run. The steps at which they occur differ, the tables are not renamings of each other, and equal tapes with different states may be continued differently, so this does not tie the halting questions together.

- [`1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RD---`](../1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RD---/README.md): 8,004,077 configurations, the last at step 10,000,000 here and step 8,004,076 there
- [`1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RD---`](../1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RD---/README.md): 8,004,077 configurations, the last at step 10,000,000 here and step 8,004,076 there

<!-- end of related machines -->
