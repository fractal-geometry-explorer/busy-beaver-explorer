# Cellular-automaton rules fitted to the chaotic 1dCA-like machines (lead 28, 5 December 2026)

The 22 open machines of the two community classes "Chaotic 1dCA-like in bouncer" (13) and "Chaotic 1dCA-like in
bell" (9) were run through one fitter, `tools/cafit/cafit.py`: take the tape at each return of the head to one end
(one snapshot per round trip, `tools/cafit/snapturn.c`), and look for the smallest radius R and table f with
`target[p] = f(source[p+d-R .. p+d+R])` at every cell well inside the part of the tape the trip rewrote, forwards or
backwards in time, the shift d free per trip. Fitted on the first two thirds of 40 round trips ending near 3·10^7
steps, tested on the last third. Raw output: `tools/cafit/results-20261205.jsonl` (three settings per machine: turn
snapshots with margins 60 and 200, end-visit snapshots with margin 60; both ends).

## Result

| rule found (cells) | machines | what it is |
|---|---|---|
| backward, R = 2, 7 windows: `earlier[p] = 1 xor later[p-2] xor later[p+2]` | 16 | the **running XOR** on 4-cell letters `1110`/`1111` (rule 102 run backwards); exact (0 wrong in the test trips) on the 6 rule-102 bouncers, `1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD` and 3 bells, 1 to 3% wrong next to the inner wall on the other 6 bells |
| forward, R = 2, 9 windows: `next[p] = 1 xor cur[p-2] xor cur[p+1]` | 1 | `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB`: three interleaved copies of rule 102 on single cells (already in its README) |
| backward, R = 3, 10 windows (not affine on cells) | 2 | the defect sea pair `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`, `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC`: the bulk V -> V/(1+z) already proved in Lean |
| none up to R = 10 | 3 | `1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC`, `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA`, `1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB` |

So 19 of the 22 are additive (GF(2)-linear in letters) in the bulk, and every one of them is the XOR rule in some
encoding: there is no second linear rule in the class. The 16 with the 7-window table are all one cell rule, which
is the running XOR on the letters s = `1110`, c = `1111` (a block `1^(4k+3) 0` is the word c^k s).

**New: `1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD` (bbchallenge 174142) is the running XOR too.** Its README asked
for "the map that one sweep pair applies to the list of block lengths k". It is the same as for the rule-102
bouncers: with s = 1, c = 0, the letter word before a round trip is the XOR of neighbouring letters after it.
Checked on the run letter by letter (`py/xor_check.py`): 4,608 round trips in 2·10^8 steps, 9,272,527 letters,
6 mismatches, all in the first eight letters next to the left-end layer. **Proved in Lean** (kernel,
`lean/Sweep.lean` and `lean/Bulk.lean` in its folder): two block rules for the rightward sweep, one pair rule for the
zigzagging leftward sweep, and `outWord ps ++ [false] = false :: pxor false (inWord ps)` for any list of blocks; the
ends are not covered.

Already known, recovered blind by the fitter (a check on the fitter, not new): the six rule-102 bouncers, the defect
sea pair, `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB`, and the nine bells, which are all the Pascal table
`1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` or its slow twin started in other states (`related.json`; the list
program of the Pascal machine, Lean). In the bells the fit covers the zone between the left end and the inner wall.

## What this means for halting

The linear part is the bulk, and in every one of these machines the bulk is already understood (or now is, for
174142). What decides halting is the part that is not linear: the right-end layer of the rule-102 bouncers and of
174142, the walls of 696, the end zone of the defect sea (shown not affine, `2026-12-05-defect-sea-zone-nonlinear`),
the inner wall and frozen blocks of the Pascal bells. A "Pascal/FIB-style proof" of the bulk does not by itself
decide any of them; it turns each into a question about a finite-state end driven by the bits that a known linear
map delivers. For the bells that question is the list program from six starts (the Pascal thread). For 174142 the
bulk is now in Lean; the next step is the same as was done for `1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---`: decode
the end layers as small machines fed one parity bit per trip.

## The three with no local rule (parked)

No table of radius up to 10 cells fits any pair of consecutive snapshots at either end, with margins 60 or 200 and
either kind of snapshot. Their READMEs describe run-length dynamics with unbounded runs (odd blocks re-encoded
between solid and alternating forms; pairs `1^a 0 (01)^b` whose two numbers trade places), which no bounded window
on cells can express. They are not linear cellular automata in this sense; parked as the lead says.

## Reproduce

```sh
python3 tools/cafit/cafit.py 1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD            # about 2 s per machine and end
python3 tools/cafit/cafit.py --margin 200 --side L 1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB
python3 tools/cafit/cafit.py --mode E --side L 1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB
python3 holdouts/1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD/py/xor_check.py 200000000   # about 5 minutes
```
