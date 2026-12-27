# 1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD

bbchallenge id 126123. One of the six-state holdouts whose halting from blank tape is open; analyzed by hand (group G02). The pages are built from [`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RB |
| B | 1LC | --- |
| C | 0LA | 1LD |
| D | 1RE | 0LC |
| E | 1RF | 1RE |
| F | 1RA | 0RD |

## What it does

Here the left side is the bouncer: about 2 new cells per round trip (square root of the steps); the right side
grows very slowly. With the head in D at the left end the tape is runs of 1 separated by single 0s, alternating
1 and 4j + 1, i.e. a string of digits j (seen up to 8). Step 28,947,103 (width 8,068) starts with runs
`1 1 1 5 1 5 1 9 1 5 1 1 1 1 1 5 1 9 1 9 1 5 ...`. One round trip later the string is completely different, with no
visible regularity.

The passes are local rewritings, proved for every n in `lean/Rules.lean`:

- `left_pass`: `(11)^n C> 1  ->  C> 1 (01)^n` (2n steps);
- `right_D`: `D> (0101)^n  ->  (1110)^n D>`; `right_E`: `E> (0101)^n  ->  (1011)^n E>` (4n steps);
- `right_ones`: E crosses `1^n` unchanged.

What happens at the boundaries between runs, where one rule hands over to another, scrambles the digits.

## Status

Open. The only halt is B reading a 1. B always follows A; A follows C reading 0 (then B reads the 0 C wrote) or F
reading 0, which needs E to read a 0 followed by another 0. Inside the tape that never happened: in 2·10^8 steps E
read a 0 about 12.5 million times and inside the tape the next cell was always a 1; all 44 visits of F to a 0 in
10^10 steps were at the blank right end. So it halts iff a `00` (with a 1 two cells after it) ever forms inside
the tape ahead of a right-moving E.

- Lean, kernel: the four pass rules (`lean/Rules.lean`); halting configurations, 10^4 steps (`lean/Blank.lean`).
  `native_decide`: 10^7 steps.
- Computed: no halt in 10^10 steps (`tools/c/tmrun.c`); `bbtools.ctl` K = 2..7 allows a halt; n-gram CPS fails.

## Notes for later

- Find what one round trip does to the digit string (it may be arithmetic on a number written in an unusual base:
  compare consecutive samples at the left end in D).
- Look for an invariant excluding `00` inside the tape (it is not a K <= 7 window language).

## Deciders tried (F11, 13 November 2026)

None closes. Each reaches a halting configuration in its abstraction, which says nothing about halting.

- n-gram CPS (`tools/c/ngramcps.c`), equal widths on both sides: a halting local configuration is reached with plain up to width 18, history 1 up to width 20, history 2 up to width 16, history 3 up to width 15, LRU history up to width 3 (larger widths ran out of the 150 s or 60 million configuration budget).
- n-gram CPS with every cell tagged by its position mod p: fails for p = 2 up to width 16, p = 3 up to width 16, p = 4 up to width 16, p = 6 up to width 16.
- n-gram CPS where each side also carries the state of a small automaton that has read that side from the far end (every automaton with up to 3 states on both sides, or 4 states on one side), with position mod 1..4 and widths 4, 6, 8: no closed set without a halt in all 120 parameter sets.
- Run-length windows (the K nearest runs of equal macro cells on each side, run lengths kept exactly below T and mod M above): fails for all 72 parameter sets (cells of 1 to 4 bits, K = 2, 4, 6, T = 2, 4, M = 1, 2, 4).
- Two-automaton closed tape language by SAT (a deterministic automaton reading each side inward, n states each, CaDiCaL): no solution for n = 2..8; n = 9 not finished in 150 s.

## Where a halt can come from

`lean/Route.lean` (kernel, written by `py/route.py`): `halt_route`, two steps before any halt the machine is in one
of: F with 0 under the head, 1 two right.


## The list question decides this machine (`lean/NoBreakB.lean`, 27 December 2026)

Kernel, no assumption beyond the hypothesis: `not_halts_of_arun`, **if the Pascal table's list machine never fails
from `EO [true, false, true, false] none true`, this machine never halts from blank tape.** That is word for word the
hypothesis of `1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---` (the Pascal table started in C, its `Mirror.lean`), so one
answer to the list question settles both.

This machine is the slow twin M (`1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF`) renamed and started in M's state B.
M's `NoBreak.lean` did this for start A only; the proof carries over to start B:

- `sim_or_breakB`: from blank tape in B, M follows the Pascal table T, also started in B, slowed down by at most 3,
  up to the first break (T in B with a 1 in one of the two cells ahead), by `Twin.lean`'s `sim_step`;
- `noBreakB_of_watched`: if the watched twin (T with a state that halts exactly at a break) started in B never
  halts, there is no break, so M does not halt (`not_halts_of_noBreakB`);
- `watched_start` (`rfl`): the watched twin from blank tape in B is after 27 steps the list state
  `EO [true, false, true, false] none true` (T's B on blank tape writes 0 and moves into C, then it is the run from
  C, 26 steps);
- the watched twin's `not_halts_of_astep` from that list state, and the renaming (`map_steps`), finish it.

The files `P121862/Twin.lean` and `P121862/watch/{Absorb,Wall,Crossing,End}.lean` are M's own, copied unchanged with
the imports renamed. What is left is the list question itself, shared with the Pascal machines.

<!-- wiki-family 2026-12-03 -->
## The six list orbits of the Wiki clusters (3 December 2026)

Every machine of the two Wiki clusters (the Pascal table `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` and its slow twin table `1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF`, each
started in several states) follows the Pascal machine's list program `astep` (`lean/End.lean` there) from one of
six starts. `holdouts/1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/c/startlist.cpp` is that machine's bit-parallel `c/bitlist.cpp` with the start as a parameter; it
matches the byte version state for state for 20,000 list steps from each start (`verify`), and `tmfind`/`tmcheck` run
the plain table from blank tape and check that the configuration of every list state occurs in the run, in order:

| table, start state | holdout | first right turn (step) | list start `EO W none p` | list states matched (machine steps) |
|---|---|---:|---|---:|
| Pascal, A | `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` | 12 | `b a`, 1 | 44,873 (10^9) |
| Pascal, C (mirror) | `1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---` | 26 | `b a b a`, 1 | 44,920 (10^9) |
| Pascal, D (mirror) | `1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB` | 46 | `b a b a a a`, 0 | 42,477 (10^9) |
| Pascal, E | `1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF` | 48 | `b a b a a a`, 1 | 45,969 (10^9) |
| Pascal, F | `1RB1RA_1RC0RF_0RD---_1LE1LF_1LF1LE_1RA0LD` (halts) | 11 | `b a`, 0 | the list program fails after 5,127 states ("even bounce blocked by far part", step 17,619,323); the machine halts at 17,825,053 |
| twin, A | `1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF` | 14 | `b a`, 1 (= Pascal A) | 33,878 (10^9) |
| twin, B | `1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD` | 29 | `b a b a`, 1 (= Pascal C) | 33,839 (10^9) |
| twin, C (mirror) | `1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD` | 28 | `b a b a`, 0 (its own) | 37,666 (10^9) |
| twin, E | `1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA` | 60 | `b a b a a a`, 1 (= Pascal E) | 32,425 (10^9) |
| twin, F | `1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE` | 11 | `b a`, 0 (= Pascal F) until list state 5,127; then a new start | 5,127, then from step 26,845,278 another 28,672 (10^9) |

(The twin table's run is compared in its state E, which `Twin.lean`'s `Sim` pairs with the Pascal machine's E on an
identical tape.) So the Wiki's "same behaviour from every start state" (and DeepMind's "E1 sibling" labels) is
literally true at the level of the list program, but it is **not an equivalence**: the six list orbits are different.
`hashes` over the first 3·10^5 list states of the six starts (`A`, `C`, `D`, `E`, `baba:0`, the twin-F restart) finds
no state in common between any two. Each machine is its own run of the same list program, and one non-halting
argument covers the cluster only if it is an invariant closed under `astep` that contains all six starts.
(`Twin.lean`'s `sim_step` is about the tables, not the start, so each twin-table machine follows its Pascal partner
up to the first *break*; only for start A is it proved, `NoBreak.lean`, that the list hypothesis rules out breaks.)

This machine is the twin table started in B; its right turns are the list states of the Pascal C (that is 1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---'s list orbit) orbit (observed). If that list program never fails, the Pascal partner never halts; this machine could still halt at a break; that is ruled out for this start too, under the same list hypothesis (`lean/NoBreakB.lean`, below).

## The near-end orbit (27 December 2026, heuristic)

The method is that of [1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF](../1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/README.md) ("The near end runs on its own"): keep only
the letters nearest the head from epoch end to epoch end (`c/nearend.cpp` there). This machine follows the list program from `EO [b, a, b, a]`, p = 1 (start C)
(observed). 37 of 37 events of the exact run (3·10^7 list steps) are reproduced: same order, same kind, same 16 nearest letters
(`py/nearend_twins.py events` in the folder of 1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE). From the 8th kept epoch on the orbit repeats
with period 17 epochs. It is the cycle of 1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF, word for word on the nearest 1,000 letters, and the list
program does not fail in it (400 epochs). So the model predicts that this machine never halts. Not a proof: that the traces of the
far part near the head die out within an epoch is observed, and so is that this run follows the list program.

## No halt in the first 10^15 steps, in Lean (27 December 2026)

`lean/LongRun15.lean` (`blank_runs_1e15`, by `native_decide`), with the jumping engine for the list program that is
explained in the README of `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF`.
This machine is the slowed copy of that table, started in state B. The run is made for the watched twin, whose table halts at a break, from step 27, list state `EO [b, a, b, a] none 1`; so no break comes in those steps, and this machine then makes at least as many.
`lean/LongRun.lean` holds the link (`runs_of_far`) and a shorter run of 10^12 steps.  The engine files are kept once, in
that folder, and copied for this machine's table when they are checked:

```sh
python3 holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/py/far_check.py 1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD
python3 holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/py/far_check.py 1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD long
```

## Pages

- [`pages/holdouts/1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD/explainer.html`](../../pages/holdouts/1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD/explainer.html)
- [`pages/holdouts/1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD/proof-status.html`](../../pages/holdouts/1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD/lean/check.sh
```

## One bounce is one row of Pascal's triangle mod 2, in Lean (`lean/TwinBounce.lean`)

Generated by `tools/cafit/twinport.py` (6 December 2026). This table is the table of the slow Pascal twin
[1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF](../1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF/README.md), states renamed (or read in a mirror), started in another state (`is_map`, checked on all
twelve entries). The twin's `Bounce.lean` proves from the table alone that one bounce turns the zone, a word of the
4-cell letters `u = 1110`, `v = 1111`, into `tmap ws`, the next row of Pascal's triangle mod 2; it is copied unchanged
into `lean/P121862/`, and `TwinBounce.lean` carries `bounce` and `bounces` over. This is the linear rule the CA fit
found in the bell (`holdouts/recent-proofs/followup/ca-fits.md`). Kernel only; the inner wall, the frozen blocks and
the right end, where a halt would come from, are not covered.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD`](../1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD/README.md): rename A→C, B→A, C→B, D→D, E→E, F→F and exchange left and right; it is this table started in state B, in a mirror
- [`1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF`](../1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF/README.md): rename A→B, B→C, C→D, D→E, E→F, F→A; it is this table started in state F
- [`1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA`](../1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA/README.md): rename A→D, B→E, C→F, D→A, E→B, F→C; it is this table started in state D
- [`1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE`](../1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE/README.md): rename A→C, B→D, C→E, D→F, E→A, F→B; it is this table started in state E

**Same tapes at another pace (observed, not proved).** Leave the states aside and compare only the tape and the place of the head. Then a large part of the first 10^7 configurations of this machine are configurations of the machines below, in the same order and up to the end of the run. The steps at which they occur differ, the tables are not renamings of each other, and equal tapes with different states may be continued differently, so this does not tie the halting questions together.

- [`1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---`](../1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---/README.md) (in a mirror): 4,990,813 configurations, the last at step 10,000,000 here and step 6,660,591 there

<!-- end of related machines -->
