# Rule-level closed sets (leads-50 of 7 December 2026, item 35)

**Result: a generic tool, sound on every test, that closes none of the nine board machines yet.** The tool is
[`tools/py/rcs/`](../../../tools/py/rcs/README.md): a closure search whose steps are symbolic runs of
`bbtools.symtm` (the moves the Lean rule files are proved with) between checkpoints, over tapes written as runs of
chosen words with counts that are exact below T or kept mod P, and n-grams of items for the tape beyond a window.
Item 35 asked for this as the shared tool of items 5, 6, 11, 12 and 16.

## Soundness and capacity

- 112 random 5- and 6-state machines halting after 40 to 10^5 steps, 6 settings each: no false closure. One real bug
  was caught on the way (a count split next to the far tape rewrote the gram link and dropped configurations; a
  179-step halter closed) and fixed before the runs below.
- 150 of 150 random 5-state machines without a halt in 20,000 steps close in at most 20,000 configurations; the saved
  sets pass the independent `check`.

## The board machines

Baseline, the existing `rwlcps` (`/mnt/project-files/closedsets/`, aligned blocks of LEN cells, counts mod M), on
the nine machines: LEN 1, 2, 3, 4, 6, T 2-3, M 2, 4, 6, K 3 and 5, 540 runs of at most 400,000 configurations:
no NONHALT.

`rcs`, three generic settings per machine (words `1,0` mod 2 and mod 3 with N = RAD = 5; words `1,0,10` mod 2 with
N = 4, RAD = 5; T = 6; seeded with 2·10^5 real steps; 150,000 configurations at most):

| machine (item) | 1,0 mod 2 | 1,0 mod 3 | 1,0,10 mod 2 |
|---|---|---|---|
| 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE (5) | abstract halt D1 | open | open |
| 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA--- (6) | open | open | open |
| 1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA--- (11) | open | open | open |
| 1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD--- (11) | abstract halt F1 | abstract halt F1 | open |
| 1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE (12) | abstract halt F0 | open | abstract halt F0 |
| 1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD (12) | abstract halt F0 | open | abstract halt F0 |
| 1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD--- (16) | abstract halt F1 | abstract halt F1 | open |
| 1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB--- (16) | open | open | open |
| 1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA--- (16) | abstract halt F1 | abstract halt F1 | open |

("open": no abstract halt, but the set still grows at the limit.)

Rule-level settings, the words of each machine's Lean rules and their checkpoint state:

- 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA--- (item 6): words `01,1,0`, checkpoint A (the ten rules of
  `lean/Rules.lean` all go from A to A), counts mod 2: no abstract halt in 400,000 configurations (T = 3, N = RAD = 4)
  or 300,000 (T = 6, RAD = 6), still growing. The growth is in the windows' small exact run lengths and in new
  4-grams of runs and short literals (clusters of stalled cursors, as the machine's README found for its own n-gram
  closures).
- 1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE (item 12): words `110,1,0`, checkpoint E, counts mod 3, T = 4: no
  abstract halt in 300,000 configurations, still growing.
- 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE (item 5): about 30 settings (words `1,0` / `1,0,10` / `1,0,01,10`,
  P = 2 or 4, T 4 to 10, N 3 to 5, RAD 3 to 8). The coarse ones (N = 3 or 4 with a small window) reach an abstract
  halt, always on a short fake tape assembled from grams near the two ends, e.g. `$ 11 0 1111 D> 1 $`; the finer ones
  reach none in 3·10^5 to 2·10^6 configurations and grow by about one new configuration per one processed.

## What the failures say

Two failure modes, the same on every machine:

1. **Fake short tapes at the ends.** With N ≤ 4 the grams let a window be continued by a tape end that never follows
   it in the run, and a tape of a dozen cells then halts in a few steps. Larger N removes these but multiplies the
   grams.
2. **Window variety.** With N = 5 or a larger window there is no halt, but every exact small count and every short
   literal near the head is a separate configuration, and the products do not saturate. Lowering T to 3 does not
   change this (item 6). This is the growth `closure.py` and `closure2.py` met on 1RB1LE_0RC1RC (the README of that
   machine): a finite set of this kind needs a coarser view away from the head than n-grams of items give.

So item 35's hope, one generic tool serving five lemmas, is not met by run-length abstraction with n-gram far tape,
at these sizes. The tool is still the right harness for the lemma threads: it takes any word list and checkpoint, so a
thread that finds the right word or token for its machine (a cursor, a digit, a gap with its arrival state) can test
closure at once, and its failure paths show exactly which fake tape gets in.

## Next steps for this tool

- An assumption mode (as `closure_bit.py`): drop configurations that break a stated lemma, to measure whether that
  lemma alone would make the set close. A cheap way to rank lemmas before a thread proves one.
- A C++ port of the item layer (Python processes about 10,000 configurations a second).
- A Lean checker for saved sets: each step is a `symtm` run that `symtm.prove` can already state and prove.

Scripts: `tools/py/rcs/rcs.py`, `tools/py/rcs/soundness.py`. Run logs: the project folder `rcs-item35/`.

## Note from the junk-shapes thread (item 16)

Every junk event of the three cascade machines has one shape: an even count c, then j blocks `0a0`, then the stop;
Lean (`JunkShapes.lean`, that thread) proves the round stops there iff 2^j <= c < 2^(j+1) and is harmless iff
c = 2^j. Safety therefore depends on an exact count against 2^j, not on words or residues, so the abstract F1 halts
above (count-blind over-approximations reaching a j >= 2 shape) are expected, and a word-level closed set would need
a carried lower bound like c >= 2^(j+1). Notes: the project folder `lead16-junk-shapes/NOTES.md`.

## Note from the carry-signatures thread (item 11)

The carry signatures of the two item-11 machines do not stay bounded (4,578 kinds by phase 50, 7,413 by phase 60 in
the twin), and the run's own reached tail halts when only the countdown X is changed (Lean, kernel:
`holdouts/1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---/lean/NotTailOnly.lean`, from that thread). So any closed set that
keeps X modulo a small number, or keeps the tail apart from X, contains a real halting configuration: the abstract F1
halt above is expected, and mod-2/3 settings cannot close. Data: the project folder `lead11-carry-sigs-20261207/`.
