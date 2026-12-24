# 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---

bbchallenge id 75094. A marker 0 drifts through a long alternating sea one cell per sweep while a base-3 counter at the right end counts the sweeps; when the marker reaches the far end a reset sweep starts the next round, one cell wider.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RF |
| B | 1RC | 0RA |
| C | 1LD | 1RE |
| D | 1LE | 0LE |
| E | 0RA | 0LD |
| F | 0RB | --- |

## What it does

Stop the run when the head reaches a new cell on the right. With `a = 10`, `c = 1110`:

    56,958,976  0 a^18 0 a^810 c a^3 c a^13 c a^5 1 a 1^2 C>0
    57,210,619  0 a^99 0 a^729 c a^3 c a^13 c a^5 c a c 1^2 C>0
    57,808,047  0 a^342 0 a^486 c a^3 c a^13 c a^5 c a c^2 1^2 C>0
    58,297,046  E>0 a^850 0^2 a^9 0^5 ...                         (reset sweep)
    58,315,798  0 a^6 0 a^843 c a^8 c^3 a 1^2 C>0

The left part is an alternating sea `0 a^x 0 a^y` (x + y fixed within a round) with one marker 0 after x copies of
`10`. The head shuttles between the marker and the right end; each round trip moves the marker one cell and
updates a counter in the right tail; the tape grows on the right only
when the counter gains a digit. Between right growths the marker moves by powers of 3 (243 x79, 81 x67, 27 x31, 9, 729
in the first 10^8 steps): the tail counts sweeps in base 3. When the marker reaches the end of the sea a long sweep
resets it and the sea grows by one cell, so the width grows like t^(1/3).

The near-duplicate `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---` behaves the same way.

## Halting

F1 halts; F is entered only from A1 (`1RF`), so a halt needs A on a 1 with a 1 to its right. (An earlier version of
this paragraph named E, which is the state of the twin's table.) In the first 10^8 steps F was entered 75,302 times,
always on a 0, 74,846 times at least 7 cells from both ends (`c/sstat.c`). Open.

## Status

Open. Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by the kernel, in 10,000,000 by `native_decide`. C: no halt in 10^9 steps (`tools/c/triage.c`) and in 10^15 steps (`c/mrun.c`, exact macro simulation). The structure described here is observed, not proved.

## First look

Growth class **power/power** (left: power, exponent 0.309; right: power,
exponent 0.349). After 1,000,000,000 steps: 4,585 cells visited (258 left of the
start, 3,474 right), 2,285 ones.

- left, step 971,116,962: `E>0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `
- left, step 991,609,360: `E>0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `
- right, step 971,665,400: `0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^2 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `
- right, step 988,347,614: `0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 `



## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 5.26x10^9 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 5 checkpoints, the last at 3.00x10^9 steps. No trip-level jump was used in this run, only the shift rules over repeated words (exact by induction, but the program is not verified).

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB--- 400
```

## Two passes, the counter digits, and what a proof has to contain (24 December 2026)

Brainstorm item 11 of 24 December asked three things about this machine and `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`: are they the same run, what
are the rules, and do the closed-set tools decide them. Short answers: they are two different runs of one table; the
rules are below and are the same for both; no closed set was found, and the experiments at the end say what kind of
invariant is missing. Everything is reproduced by [`py/passes.py`](py/passes.py) (`rules` is an exhaustive check
against the table; the other commands are bounded runs with the C helpers in `c/`).

**One table, three runs.** This table started in state B is `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`, and started in state D it is the mirror image of
`1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB`. So every rule that holds for arbitrary tape holds for all three, including the Coq lemmas of
`1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/busycoq/G13Rules.v` read in a mirror. The runs themselves stay apart: the tapes at the reset sweeps (head at
the leftmost visited cell) of the three start states have no member in common in 4·10^10 steps each (984, 1,009 and
979 reset tapes; `passes.py samerun`). Two runs that ever met would share every later reset tape.

**The rules: two passes.** The run alternates between a pass to the left and a pass to the right
(`passes.py rules` checks each rule for every surrounding tape):

- *Left pass.* D stands on the second cell of a pair. `10` becomes `01` and `11` becomes `00`, and D goes on to the
  pair on the left. A pair that begins with 0 ends the pass: `01` becomes `00`, `00` becomes `01`, and A starts on the
  second cell of that pair.
- *Carry.* A reads one of nine words, which form a complete prefix code. Five are rewritten and the carry goes on
  behind them: `01` to `10`, `101` to `100`, `1000` to `1010`, `0010` to `1110`, `10010` to `10110`. Three turn it
  round: `000` becomes `001` and `10011` becomes `01000` with D on the cell before the word; `0011` becomes `0000`
  with E on the cell before the word (E on a 1 writes 0 and hands to D one cell further left, which is what shifts
  the pair grid by one cell; E on a 0 starts the carry again). The ninth word, `11`, halts.

So the machine halts exactly when a carry starts a word with `11`. (The left pass over `00` followed by a 1 is the
same event: the pass writes `01` and the carry then reads `11`.)

**The counter on the pair grid.** At the turns of the left pass at the marker, read the tape right of the head in
pairs. A sea is `(01)^k`. A digit is the pair `00` followed by `01`, `11` or `10` (values 0, 1, 2; written `ka`,
`kb`, `kc` below with k the width of the sea in front of it). The carry rules above are exactly "add one in base 3":
`00 01` bounces as `00 11`, `00 11` bounces as `00 10`, `00 10` becomes `11 10` and the carry goes on to the next
digit; the next left pass turns `11 10` back into `00 01`. A carry out of the last digit meets blank tape, which
bounces it as `00 10`: a new top digit of value 2 (99% of the lists end in one). In the first 3·10^8 steps, 92% of the 153,727 turns with a 1 under the head are digit lists of this form
(94% for start B, 93% for start D), with the low digit 0, 1, 2 a third of the time each; the rest are the stretches
after a round end where part of the list sits one cell off the grid (`passes.py digits`).

The marker is a phase boundary: a pair `00` between a sea already shifted by the left pass and one not yet shifted,
and each sweep moves it one pair to the right. Left of it the tape is `0 S (0 S)? (11 S)* (1110)*` with `S` a sea
(33 shapes in all, 98.6% of them just `0 S`). The `11` there are digits the marker has passed: a round does not end
by "resetting" the counter. The marker walks over the low digit and counts on in the next sea with the next digit as
low digit, and only when a round ends on a low digit of value 1 does the left pass run through all the passed digits
back to the left end (the reset sweep), which turns them into digits of value 0 again.

**Which tapes halt.** `passes.py lists`, `marker`, `resets`, `windows`:

- Changing long seas or digit values alone rarely matters: 2,000 lists taken from the run with every sea of 2 pairs
  or more redrawn (2..30 pairs), and 2,000 with every digit value redrawn, never halt in 10^7 steps (a scratch
  test, not in the script).
- Narrow digits (width 0 or 1) are different. Of the 16,065 lists of 3 to 5 narrow digits below a top digit, 46 halt
  within 200,000 steps, for example `0b 0c 0c 0b` and `1a 0a 0c 0b`. No pair of adjacent digits is missing from the
  real run, so the real lists are not kept apart from these by a forbidden pair.
- The real run does carry such clusters, and it is the lengths of the two left seas that keep it away from the halt.
  At step 2,962,044 the digits are `71b 1b 0c 0b 0b 0c` behind a left sea of 250 pairs. With a left sea of 20 pairs
  the same tape halts when the marker distance (71 in the run) is 1, 3, 7 or 9, and for no distance up to 329 when
  the left sea is 200 pairs. A second list (step 2,964,602) halts for distances 10, 12, 16 and 18 only.
- At the reset sweeps the tape is `0 A> (10)^n` and a tail. Of the 617 reset tapes of the first 3·10^8 steps of the
  three runs, 3 (all of start B) halt when n is replaced by a smaller number: by an odd n in 19..53, in 51..85 and in
  13..23, where the run has n = 750, 1,391 and 1,488. No other n up to 1,600 halts for these three, and no n up to
  600 for the other 614. Redrawing every long sea at once gives 4 halts in 7,404 tapes (none for start A).

**What this says about a proof.** The halt is not excluded by the shape of the tape alone: a regular set that leaves
the sea lengths free contains halting tapes, both in mid round and at the resets. In every case seen, a cluster of narrow
digits is dangerous only if a round ends before the counter has carried into it, that is if the round is shorter
than about the place value of the cluster (below 100 sweeps in these cases) and of the right parity; this reading
of the data is not proved. The real rounds are
far longer, because the main sea only grows. So the missing invariant is an inequality between the round length and
the depth of the narrow clusters, plus the round map that creates those clusters; it is not a closed tape language
of the usual kind. That also explains the earlier failures listed under `1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB`.

**Closed-set searches tried here** (all negative):

- `tools/c/ngramcps.c` from blank tape: UNKNOWN at widths 8, 12 and 16 on both sides and at 6 left, 20 right; not
  closed after 3·10^7 configurations at 20/20 and after 6·10^7 at 6/28 and 8/36. The same decider seeded from the real configuration
  at step 10^8 (so that the small early tapes are not in the set): UNKNOWN at 8, 12, 16 and at 12 left, 20 right.
- `tools/py/rcs/rcs.py` with `words=10 P=1 T=2 RUNMIN=2 LITMAX=4 N=3 RAD=4 CHECK=E0`: 834,568 configurations seen
  after 200,000 processed, queue still growing.
- [`py/tcps.py`](py/tcps.py), written for this machine: the n-gram decider on tokens `0`, `1` and `S` = `(10)^m`
  with any m of at least K, so that a sea of any length is one token. Started from the real configuration at step 3·10^6 with K = 3, windows of 6/6 and 8/10 tokens
  reach a halt (the first unreal step glues a wrong digit behind a 10-cell window of narrow digits); at 8/14 it
  passes 3·10^6 configurations. The clusters of narrow digits are longer than any window that stays affordable.

Next steps, in order: the round map on digit lists (which low digit ends a round how, and what the off-grid stretch
writes; the three proved cases `pop_g`, `low2b` and `transfer` of `G13Rules.v` are the on-grid part); then a bound
on the place value of the narrow clusters it creates against the length of the main sea.

## Pages

- [`pages/holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/explainer.html`](../../pages/holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/explainer.html)
- [`pages/holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/proof-status.html`](../../pages/holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/proof-status.html)



## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/lean/check.sh
gcc -O2 -o mrun holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/c/mrun.c && ./mrun 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB--- 2 1000000000000000
gcc -O2 -I tools/c -o sstat holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/c/sstat.c && ./sstat 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB--- 100000000
python3 holdouts/1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/py/passes.py rules      # then: digits, lists, marker, resets, windows, samerun
```

## Later

- Decode the tail exactly: which words are the base-3 digits, and the rule for a carry.
- From that, the marker's start position after each reset, and whether E can ever meet `1 1` (the F1 halt).
- The twin `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---` probably has the same proof.
- BECv1 and IndBEC (5 December 2026): BECv1 fails at its binary carry rules (`HL2`, `HL4`, `HE0`) for this table, and no
  binary counter of that shape exists here. The time limit was its start goal simulating forever. The counter is ternary
  and matches the four digit rules of IndBEC's `side_3ary_Pos_inc_rule`, but it wraps from `T d2^k` to `T d0^(k+1)`, so the
  rule's top-end clauses fail. See [`tools/busycoq_templates/bec/`](../../tools/busycoq_templates/bec/README.md).

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`](../1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---/README.md): rename A→E, B→A, C→B, D→C, E→D, F→F; it is this table started in state B
- [`1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB`](../1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/README.md): rename A→C, B→E, C→F, D→A, E→B, F→D and exchange left and right; it is this table started in state D, in a mirror

<!-- end of related machines -->
