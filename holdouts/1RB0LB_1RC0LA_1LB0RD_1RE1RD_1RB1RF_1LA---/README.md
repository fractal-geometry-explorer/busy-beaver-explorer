# 1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---

bbchallenge id 104106. One of the six-state holdouts whose halting from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LB |
| B | 1RC | 0LA |
| C | 1LB | 0RD |
| D | 1RE | 1RD |
| E | 1RB | 1RF |
| F | 1LA | --- |

**Family:** Nested ternary counter with an exact regime law (segments drained by 3^j per event).

A nested ternary counter: the tape is a list of segments of 111-blocks; an exact three-step law drains the oldest segment by 9 per generation until it runs out at P_14 (step 2.5x10^18). An exact model of the whole tape (16 November 2026) follows the run through that collapse and through the middle collapse at 2.06x10^35 steps, and a lean accelerator (17 November) on through a middle collapse at 2.58x10^54 and the collapse of the third regime's oldest segment at 2.8x10^54 to 3.0x10^54, and (18 November) through the end counter running out at 4.8x10^54 and about 87 more middle collapses, without a halt, to 6.1x10^135 steps.

## Equivalence

`1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---` (b1, id 104106) and `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---` (b2, id 44149) have the same table, started in different states: relabelling A->C, B->A, C->B turns b1's table
into b2's, so b2 from blank is b1 started in state B. That is another run of the same table, not the same run: the two share no configuration in 10^7 steps (see Related
machines). At the right records the right ends of their tapes agree (the rest of the tape differs), and the law below holds for both with one constant changed: c0 = 161 for b1, 38 for b2.
This analysis (and its scripts, in `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/`) covers both.

## What it does

At each step where the head writes a new cell on the right in state D or F, the tape, written as lengths of runs of
1s (the single 0s between runs left out), is

    2 3^16 5 3 5  3^a1 5 3^a2 5 ... 5 3^am  TAIL

blocks `111` separated by single 0s, cut into segments by markers `11111`. The list L = [a1, ..., am] is the state.
Between two such events the head sweeps the whole tape (16 shift rules in `lean/Rules.lean`), so the far (left)
side grows like the square root of the time and the right side very slowly.

## The map

The events come in a cycle of three, P_n, Q_n, R_n (n = -1, 0, 1, ...). With k = n + 1:

    P_n = [g_n, y_n(n), ..., y_n(0), c_n]    g_n = 2*3^(n+5) - 28
                                             y_n(j) = 3^(j+2) * (17 - n + j) - 27
                                             c_n = c0 - 2n     (c0 = 161 for this machine)
    Q_n = [g, g - 3^(k+1) + 1, y_1 - 3^k, ..., y_k - 3, c]           from P_n = [g, y_1..y_k, c]
    R_n = [a + 2*3^(k+4), b - 3^(k+1), z_1 - 3^k, ..., z_k - 3, c - 1]  from Q_n = [a, b, z_1..z_k, c]
    P_(n+1) = the same step again, from R_n

So the segment with i segments on its right loses 3^(k+1-i) blocks per event, the first segment keeps growing, and
each generation adds a segment. A generation costs about 9 times the previous one: P_n is reached at step

| n | b1 step | n | b1 step |
|---|---|---|---|
| -1 | 223,281 | 7 | 526,388,511,969 |
| 0 | 505,965 | 8 | 4,734,432,301,285 |
| 1 | 1,881,665 | 9 | 42,600,703,431,937 |
| 2 | 11,227,329 | 10 | 383,378,775,170,313 |
| 3 | 86,702,753 | 11 | 3,450,326,315,986,929 |
| 4 | 740,547,553 | 12 | 31,052,688,869,335,161 |
| 5 | 6,549,323,129 | 13 | 279,473,455,907,952,089 |
| 6 | 58,601,296,349 | | (b2: P_13 at 279,473,455,907,774,113) |

The law holds while every count stays >= 0. The oldest segment y_n(0) = 9(17 - n) - 27 loses 9 per generation:
y_13(0) = 9, y_14(0) = 0, and Q_14 would need 0 - 3. **The regime ends at P_14.**

**The exact run through the collapse (13 November).** `c/msim.c` ran 55 minutes from blank tape, to step
229,416,990,524,183,704,810, without a halt (`data/b1_far.txt`). The events after P_13:

| event | step | end of the list |
|---|---|---|
| Q_13 | 627,262,429,067,109,861 | on the law |
| R_13 | 1,372,524,234,994,915,593 | on the law |
| P_14 | 2,515,258,871,431,441,221 | on the law: ..., 1431, 378, 81, 0, 133 |
| first new cell on the right after the collapse | 16,989,897,072,297,977,885 | ..., 1341, 348, 204 (second regime) |

(`py/bmap.py b1 saved data/b1_far.txt` checks every event before P_14 and then stops at P_14, because its parser
does not read a segment of length 0; P_14 was compared with the law separately. For b2 only the events that write a
new cell on the right are in the file, two per generation.)

So the law held to its last event, the collapse did not halt, and the second regime starts with the end counter
at 204, which is what the shortened runs below had forecast.

## Halting condition

Not known. Halting needs the head in state D on a 0 with `1 1` to its right (D0 → 1RE, E1 → 1RF, F1 halts), which the law never produces. The first collapse did not produce it either (exact run). Whether a later collapse can needs a rule for the collapses, which is not known yet.

## Beyond P_14 (forecast from shortened tapes; its first part is now confirmed)

The law is right-anchored (a segment's loss depends only on how many segments lie to its right), so the right end of
the real P_13 is also the right end of a short configuration: the m oldest segments y_13(m-1..0), the end counter
c_13, and the generator g = 2*3^(m+4) - 28 that belongs with m segments. `py/bcollapse.py` builds it and runs the
macro simulator. For m = 3, 4, 5 the run passes P_14 and the collapse without a halt; the right end (independent of
m) settles into a second regime of the same kind, e.g. for b1 and m = 4 `[78704 | 37881, 20628, 38529, 12096, 1341,
348 | 204]`, the end counter jumping 133 -> 204 (b2: 12 -> about 81). In that regime the oldest element (321) drops
about 9 per cycle, so the next collapse is about 36 generations later, near 1e46 steps; for b2 the end counter (-2
per cycle) runs out at about the same time, so which happens first is not clear.

## Reproduce

All scripts are in `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/`:

```sh
python3 py/bmap.py b1 direct 1e9       # the law against every D/F right record of the direct run (c/evrun.c)
python3 py/bmap.py b1 saved data/b1_msim.txt   # against every snapshot of the saved macro run (to 2.8e17)
python3 py/bmap.py b1 macro 1e15       # a fresh macro run (c/msim.c), reaches P_10
python3 py/check_msim.py 2e9              # the macro simulator against tools/c/tmrun.c
python3 py/bcollapse.py b1 4 1e14      # the collapse at P_14 on a reduced configuration
```

`data/b1_msim.txt` and `data/b2_msim.txt` are `c/msim.c MACHINE 4 1e18 - 1`, stopped by hand at 2.8e17 steps;
`data/b1_far.txt` and `data/b2_far.txt` are `c/msim.c MACHINE 4 1e36 - 1 r 3300` (55 minutes, to 2.3e20 steps).

## Deep runs of the whole family (13 November)

`c/msim.c` is not specific to this machine. `py/deep.py run 240` ran it on the 45 machines of the family of block-list
countdown counters (the list is `data/deep.json`): for each one it tries blocks of 2 to 10 cells for 6 seconds, keeps
the size that gets furthest and runs it for 240 seconds from blank tape (this machine and its twin: 55 minutes).
**No machine halted.** `py/deep.py verify` compares the macro run with the direct simulator `tools/c/tmrun.c` after
2x10^9 steps for every machine at the block size used: state, head position and tape agree for all 45. These are
bounded runs and say nothing about later steps.

| machine | block | steps without a halt | seconds | ended |
|---|---|---|---|---|
| `1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF` | 6 | 2.48e+15 | 240 | ran out of room for runs |
| `1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---` | 6 | 7.72e+15 | 240 | ran out of room for runs |
| `1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA` | 6 | 6.60e+17 | 240 | still running |
| `1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---` | 6 | 8.95e+17 | 240 | still running |
| `1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---` | 4 | 9.31e+17 | 240 | still running |
| `1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB` | 4 | 1.24e+18 | 240 | still running |
| `1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA` | 6 | 2.17e+18 | 240 | still running |
| `1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---` | 6 | 2.46e+18 | 240 | still running |
| `1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---` | 4 | 2.49e+18 | 240 | still running |
| `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` | 4 | 5.11e+18 | 240 | still running |
| `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC` | 6 | 5.93e+18 | 240 | still running |
| `1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE` | 6 | 6.65e+18 | 240 | still running |
| `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD` | 4 | 7.06e+18 | 240 | still running |
| `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---` | 4 | 7.11e+18 | 240 | still running |
| `1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_---0RA` | 6 | 7.19e+18 | 240 | still running |
| `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD` | 6 | 7.45e+18 | 240 | still running |
| `1RB0LC_1LC0RE_1LD1LB_1LA1LD_1RF0RA_---1RE` | 6 | 7.59e+18 | 240 | still running |
| `1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---` | 8 | 1.11e+19 | 240 | still running |
| `1RB1RD_0LC0LB_0RE0LD_1LB0RB_1RF---_0RA0RC` | 6 | 1.24e+19 | 240 | still running |
| `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD` | 6 | 1.29e+19 | 240 | still running |
| `1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD` | 7 | 1.54e+19 | 240 | still running |
| `1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA` | 6 | 1.68e+19 | 240 | still running |
| `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` | 6 | 1.73e+19 | 240 | still running |
| `1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---` | 6 | 1.77e+19 | 240 | still running |
| `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD` | 7 | 1.97e+19 | 240 | still running |
| `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD` | 6 | 2.00e+19 | 240 | still running |
| `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` | 6 | 2.00e+19 | 240 | still running |
| `1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC` | 6 | 2.04e+19 | 240 | still running |
| `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` | 8 | 2.11e+19 | 240 | still running |
| `1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---` | 8 | 2.12e+19 | 240 | still running |
| `1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---` | 8 | 2.12e+19 | 240 | still running |
| `1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---` | 4 | 2.59e+19 | 240 | still running |
| `1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF` | 6 | 2.72e+19 | 240 | still running |
| `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---` | 8 | 2.78e+19 | 240 | still running |
| `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` | 8 | 3.06e+19 | 240 | still running |
| `1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---` | 6 | 3.84e+19 | 240 | still running |
| `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA` | 6 | 4.49e+19 | 240 | still running |
| `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB` | 6 | 4.97e+19 | 240 | still running |
| `1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF` | 6 | 5.10e+19 | 240 | still running |
| `1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB` | 9 | 5.31e+19 | 240 | still running |
| `1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF` | 10 | 5.32e+19 | 240 | still running |
| `1RB1LE_0LC1RE_---1LD_0RD1LA_0RF1RF_1RA0LB` | 10 | 6.00e+19 | 240 | still running |
| `1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB` | 10 | 8.13e+19 | 240 | still running |
| `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---` | 4 | 2.28e+20 | 3300 | still running |
| `1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---` | 4 | 2.29e+20 | 3300 | still running |

## Further work

A rule for the collapses: what the right end looks like after a segment runs out, as a function of the counts. With
that, the run could be followed from regime to regime by computation (the second collapse near 1e46 steps); a
proof of the regime law for all n (one generation as a Lean theorem from the shift rules) would lift the trusted
part to the kernel level.

## Long accelerated run (16 November 2026)

Goal: jump whole generations and collapses, past the forecast collapse near 10^46 steps. No halt was found, and the
run did not get past the next collapse. That collapse comes earlier than forecast, and it is of a different kind.

New tools (in `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/`, shared by both machines):

* `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msimev.c` is `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` with exact right records. It prints the step count and the tape (as runs of blocks)
  each time the head enters a new rightmost cell in a given set of states. It accepts a run-length start tape
  (`rle:FILE`), so tapes with very long segments can be started directly. Check: all 49 D/F right records up to
  2x10^8 steps agree exactly with the direct simulator, lists and step counts both.
* `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/lawev.py` implements the general event law and parses the msimev records. `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/track.py` alternates between
  the law and reduced exact runs at collapses. `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/midwin.py` is the middle-collapse experiment.
  `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/rsim.py` is a generic recursive-rule prover; it found no rules here (the junction digits keep whole-tape
  signatures from recurring), and nothing below uses it.

Findings:

1. **General law (trusted).** At D/F right records the list is [g, y_1..y_s, c] (generator, segments, end counter),
   and the events cycle birth, drain, drain:
   * birth: [g, y.., c] -> [2*3^(s+4)-28, g-3^(s+1)+1, y_i-3^(j+1), c]
   * drain: [g+2*3^(s+3), y_i-3^(j+1), c-1]

   Here j is the number of segments to the right of y_i. The generator reset at a birth is new; in regime 1 it
   cannot be seen, because g is already 2*3^(s+4)-28 there. At every P event each segment is exactly
   a*3^(j+1)-27, and every event lowers every coefficient a by 1.
2. **The first collapse, reproduced from the law alone (trusted).** `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/track.py` simulates the collapse at P_14
   exactly on reduced tapes with m = 4, 5 and 6 kept segments. It splices the three outcomes into the full list,
   fitting the newborn left entries as A*3^s+B (e.g. 324*3^s-28 and g-2*3^(s+1)+1) and draining the hidden segments
   by E = 10 events. The resulting 18-entry list equals the real list at step 16,989,897,072,297,977,885. Every
   later record in `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/data/b1_far.txt` and `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/data/b2_far.txt` matches the spliced list continued by the law (the end
   counter to within 2).
3. **The next collapse is in the middle (event 107).** The law, run on from there, reaches P event 105 with
   coefficients (from the left) 51, 48, ..., 12, 9, 24, **2**, 35, 426, 399, ..., 75. The same holds for both
   machines; only c differs (170 for b1, 47 for b2). At event 107 the segment with a = 2 (j = 15, born at the
   first collapse) goes negative. Its position is 18th of 35, not the right end. The step at that point is about
   0.4654*g^2 with g = 300,189,270,593,998,214, which is about 4x10^34 (heuristic fit). The 10^46 forecast assumed
   that the oldest segment runs out first, and is superseded. For b2 the end counter would run out near event 176,
   so the middle collapse also comes first there.
4. **Middle collapse: unresolved here; resolved by the whole-tape run below.** `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/midwin.py` runs a window around the dying segment exactly, keeping 3 or 7
   neighbours on its left and 3 on its right, with a canonical generator in front. The 7-neighbour run went 3000 s,
   to 1.15x10^19 steps (`holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/data/b1_midwin_l7q3.txt`). Neither run halted, and neither returned to the law. The
   generator becomes small and irregular, and the left neighbours carry over with coefficients one lower and a
   remainder. New births come with coefficients near 497 that fall by 3 per generation. The right part keeps
   draining as before. A model with the left part cut off is therefore not faithful: the collapse merges the
   generator region, and a real resolution needs the whole tape left of the dying segment, which is about 10^17
   blocks wide. So halting is still undecided, and the run so far is exact only up to the first collapse plus
   its law continuation.

Reproduce: `python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/track.py b1 200 /tmp/b1track.log` (it stops at the middle collapse with a note);
`python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/midwin.py 7 3 170 3000`.

## The whole tape as one counter, and the middle collapse (16 November 2026)

Goal: follow the exact run through the middle collapse forecast above, which needs the whole tape, not a window.
Result: **the middle collapse comes at about 2.06x10^35 steps, and neither machine halts there.** Both runs were
followed far past it: b1 to 8.2x10^51 steps, b2 to 2.6x10^54. No halt was found. Halting is still open.

The model. Between two right-end records the head bounces at the left end, and each bounce sends a carry to the
right through a ternary counter that spans the whole tape. A *sample* is the head on a new leftmost cell, in state
A (b1) or C (b2). Read mirrored (the machine `1LB0RB_1LC0RA_1RB0LD_1LE1LD_1LB1LF_1RA---`, or its twin), a sample is
a list of digits, each a run of r blocks `1000` followed by a wall: Z = `100000` (digit 0), O = `1010` (digit 1),
T = `111000` (digit 2), plus a few walls of other shapes that turn up near collapses and births (`b1_1` = `10`,
`b1_2`, `b1_6`, `b2_2`, `b2_3`, named automatically). The tools, in `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/`:

* `cdigits.py` is the digit model. One sweep (one bounce) is a symbolic run of the machine
  (`tools/py/bbtools/symtm.py`) on a window that holds the carry chain and the digit where it stops, with long
  runs as variables; each rule is cached by its window shape. Check: `python3 cdigits.py check 1e7` compares every
  sample of the direct run with the model: 12,348 sweeps for b1 and (to 2x10^6 steps) 4,655 for b2, no mismatch.
* `tacc.py` stacks sweeps into counter macros, Inc(L) for a place L counted from the far end (the macro algorithm
  of `holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py/macro4.py`; `caccel.py` is the same counted from the
  head's end, which is not stable here). A macro is derived once per window shape and stands for exactly the
  sweeps it replaces, step counts included; repeated rounds are skipped in bulk while every run stays in the class
  it was derived for. Check: `python3 tacc.py test 1e6 5e6` (and `... b2`): every landing point of 5.07 million
  sweeps equals the plain sweeps, states and step counts.
* `farcheck.py` is an independent check of the long run: it converts the accelerated state just before
  1.7x10^19 steps back to a tape and runs `c/msimev.c` (a block macro simulator that shares no code with the
  model) from it; every later record of `data/b1_far.txt` (the earlier exact msim run, to 7.4x10^19) must come out
  at the same step with the same tape. All three records agree: same tape (as runs of 1s, up to the end run the head is writing) and the step
  count to within 10 (msim reports at the end of its macro step, 8 to 10 steps after the head reaches the new cell).
* `digits_lean.py` proves the 8 most used sweep rules (of the direct run to 2x10^6 steps) in Lean for all lengths of
  the long runs, `lean/Digits.lean` (and the same for b2 in its own folder); 1,210 of the 5,014 sweeps of b1 to
  2x10^6 steps are instances of them.

What the run shows (b1; b2 goes through the same events with different constants, at nearly the same step counts):

1. The accelerated run reproduces every law event checked: the segment lists of the P_n events (for example
   90, 351, 1188, 3861, 12366 with generator 39338 at P_4), P_14 and the first collapse, the end counter 204 after
   it, and the three later msim records of `data/b1_far.txt`.
2. The middle collapse. At 2.060x10^35 steps the segment of coefficient 2 (j = 15, born at the first collapse)
   runs out, as the law said, but later than the 4x10^34 fit. A wall `10` appears in its place, and the two
   neighbouring segments merge: 473,513,913 and 2,841,083,638 become one segment of 3,314,597,534. The counter
   passes through a stretch of mixed O and T digits, then settles into a new all-Z regime. Nothing near a halt
   happens (the halting transition needs state D on a 0 with `1 1` to its right).
3. The new regime (third). From the far end: the end counter c, the segments, each about 3 times the last, the
   newest and largest ones, then a small pair [a, b] with 54a + b = 7262 (a a multiple of 3 between 0 and 132),
   then the fixed part. Each generation takes about 9 times as long as the one before, and c drops by 2 per
   generation, as in the first regime: c = 155, 153, 151, ..., 133 at 8.2x10^51 steps for b1, and 32, 30, 28, ...
   for b2.
4. What comes next. The oldest segment (second from the far end) loses 9 per generation, as y(0) did in the
   first regime: 123, 114, 105, ..., 26 at 8.2x10^51 steps for b1, so it runs out in about 3 more generations,
   near 10^54 to 10^55 steps; that is a collapse of the first kind (the fuse at P_14), now in the third regime.
   For b2 the constants are smaller: at 2.58x10^54 steps the end counter is 3, the oldest segment 3, and a
   segment of 162 blocks has appeared in the middle of the list (another middle collapse under way). All three
   come due within the next generation. The run stopped there because deriving the next macros took more than
   the 14 GB of memory available; nothing in it was near a halt. Getting past this point needs a leaner macro
   cache, not a new idea.

Reproduce (each run checkpoints and can be resumed):

    cd holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py
    python3 cdigits.py check 1e7
    BLAST=1000 python3 tacc.py test 1e6 5e6
    BLAST=1000 MEMO_MAX=300000 SPEC_MEMO_MAX=300000 FULLLOG=/tmp/b1full.log python3 tacc.py run 1e6 28000 /tmp/b1.pkl
    BLAST=1000 MEMO_MAX=300000 SPEC_MEMO_MAX=300000 FULLLOG=/tmp/b2full.log python3 tacc.py run 1e6 28000 /tmp/b2.pkl b2
    python3 farcheck.py b1
    python3 digits_lean.py b1 --check; python3 digits_lean.py b2 --check

`FULLLOG` gets one line with the whole digit list each time the number of digits or the first digit changes;
the main log prints the state every few minutes. BLAST=1000 keeps the last run exact (it is always small), and
the memo bounds keep memory below about 5 GB.

## A lean accelerator, and the collapses at 2.58x10^54 and 3.0x10^54 (17 November 2026)

Goal: get past the point where the counter-macro run stopped (8.2x10^51 steps for b1, 5.3x10^53 for b2; deriving
its macros there needed more than the 14 GB of memory available) and reach the collapses that were due next. Result:
**both machines pass the middle collapse at 2.58x10^54 steps and the oldest-segment collapse at 2.8x10^54 to
3.0x10^54 steps without halting, and both runs are now at 3.09x10^54 steps.** Halting is still open.

`py/lean.py` uses the digit model of `py/cdigits.py` and needs no macro cache. Two exact facts make it work:

1. **The counter rule.** A sweep whose carry chain passes the T digits q..s+1 and stops at digit s turns the T digits
   into Z, raises digit s by one, and takes 1 block (stop on Z) or 2 blocks (stop on O) from the run of digit s+1.
   A run of r blocks in the chain costs 12r + 16 steps, and a stop on O costs 2 steps less than a stop on Z. This was
   checked by symbolic sweeps for stop runs 0 to 9, top runs 1 to 9 and chains of every shape tried; it is what the
   regime law of the right end looks like at the left end.
2. **The low end is periodic.** Take N, a digit with a big run, and S, everything below it (in the third regime: the
   pair a, b and the small gadget at the end of the tape). S sees nothing of the rest of the tape except N's wall,
   so it repeats exactly. In the third regime one period is 14,976 sweeps: N sends 44 carries into the counter above
   it and grows by 7,348 blocks.

So `lean.py` finds the period of S by exact sweeps (Brent's cycle search). Each sweep whose window reaches N is run a
second time with N's run larger by one, which checks that S does not depend on N's run and gives that sweep's step
count as a function of it. Then it does T periods at once in closed form: ternary addition of T*E carries at the
bottom of the counter, the block losses (each a sum over a period-3 pattern), and the step count (arithmetic
series). T is the largest number of periods for which no carry leaves the counter and every run stays >= 1. The
event that blocks the next period (a carry into the far end or into an odd wall) is run exactly. Then S is run on
exactly to the start of its period, and the next jump follows.

Checks (all exact equalities, states and step counts):

* `python3 py/lean.py test CKPT` compares jumps of 1, 2, 3, 5 and 13 periods with plain sweeps: equal at 8.2x10^51
  (b1), next to a small digit after the middle collapse (b2, up to the largest allowed jump of 26 periods), and for
  the 4.26-million-sweep period of the fourth regime (1 and 2 periods, 8.5 million sweeps).
* `python3 py/lean.py verify line0 FULLLOG` runs from the first state of the counter-macro run's full log to every
  later line and compares. All 206 lines of b1 (2.25x10^35 to 8.16x10^51, through the middle collapse at
  2.06x10^35) are equal, in 11 minutes. For b2, all 482 lines checked from line 100 on (3.8x10^14 to 1.3x10^53 steps) are equal. These
  logs are in the project folder, not in the repository (295 MB in all).

What the runs show (b1 and b2 go through the same events at nearly the same step counts; the right ends of their
tapes agree, only the end counter differs):

1. **To 2.58x10^54 steps, the third regime as forecast.** The oldest segment loses 9 per generation, 26 at 8.2x10^51
   down to 3 at 2.58x10^54 (b1). The end counter drops by 2 per generation, 133 down to 126 for b1. For b2 it is at
   3. From the earlier run's checkpoints this took about 10 minutes for each machine.
2. **The middle collapse at 2.5824x10^54 steps.** A middle segment runs out (15 blocks, then 0). The digit it leaves
   (wall `b1_6`) and its neighbours are resolved in a few carries, and the counter goes on. No halt.
3. **A fourth regime.** After that, the low system is nested one level deeper. The pair a, b now sits inside a
   second pair x, y: x counts down, y grows by about 7,300 blocks per 14,976 sweeps, and when x runs out y merges
   into the big digit above. The start values of the x, y pairs repeat with period 4,257,468 sweeps, during which N
   sends 1,383 carries up and grows by 2,072,117 blocks.
4. **The oldest segment runs out.** It reaches 0 blocks at about 2.76x10^54 steps. Its wall then counts Z, O, T as
   an empty digit. At 2.8214x10^54 the carry it passes reaches the far end: the end counter goes 126 -> 127 (b1) and
   3 -> 4 (b2). At about 3.02x10^54 the empty digit is absorbed into the end counter. The tape loses that segment,
   and the next one (293 blocks) becomes the oldest. No halt anywhere: the halting transition (state D on a 0 with
   `1 1` to its right, at the right end of the tape) never comes up.
5. **Where the runs stand.** At 3.093x10^54 steps (b1: 3,093,119,948,897,520,980,264,650,467,058,210,255,920,661,012,668,767,926;
   b2: 3,093,119,948,897,520,980,264,579,279,963,217,281,792,578,051,434,039,981) the far end is `[125]b1_6 [293]Z ...`
   for b1 and `[3]b1_2 [0]b2_3 [293]T ...` for b2. The odd walls at the far end change only when a carry reaches
   them. The next events that could matter are b2's end counter, at 3 blocks and 2 fewer per generation, and the
   next oldest segment, 293 blocks.

Reproduce (each run checkpoints after every jump and can be resumed from its checkpoint or from a state line):

    cd holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py
    python3 lean.py test CKPT.pkl                    # a tacc.py checkpoint, e.g. the one at 8.2e51 steps
    python3 lean.py verify line0 b1full.log          # FULLLOG of tacc.py run (b2: add b2)
    python3 lean.py run ../data/b1_lean_last.txt 86000 /tmp/b1lean.pkl
    python3 lean.py run ../data/b2_lean_last.txt 86000 /tmp/b2lean.pkl b2

`data/b1_lean.log` and `data/b2_lean.log` are the logs of the runs (one line per jump: periods done, step count, the
far end and the bottom of the tape). `data/b1_lean_last.txt` and `data/b2_lean_last.txt` hold the last state (sweeps,
steps, digit list) of each run.

## Cycle reuse, and a regular run of collapses to 6.1x10^135 (18 to 20 November 2026)

Result: **both machines run on from 3.09x10^54 to 6.1x10^135 steps without halting**, through the end counter
running out (b2) or merging (b1) at 4.8x10^54 and about 87 more middle collapses. Halting is still open.

**Faster jumps.** Each generation used to cost about 30 minutes, mostly spent learning the same period of S again
after the carry that leaves the counter. `py/lean.py` now keeps each learned period with, for every phase, the hash of
S's state, the base step count so far, and at each recorded sweep a copy of S and of N's wall. When the next period
is blocked, it jumps to the blocking sweep inside the period (the prefix of the period in closed form, S taken from
the copy), runs that sweep and the far-end sweeps after it exactly, and then continues on the same cycle from the new
phase, checked by the hash of S's state. Learned periods are cached, and after a collapse S is matched against the
cache sweep by sweep, so a cycle seen before is never learned again. A generation now takes seconds.

Checks (exact equalities, states and step counts): `lean.py verify` again reproduces all 206 logged states of b1's
counter-macro run and all 482 checked states of b2's. The new code also reproduces the states logged by the old code
past 3.09x10^54 (7 per machine, to 3.21x10^54). With the cache, it reproduces all 47 states the uncached code logged
for b2 from 5.1x10^55 to 2.8x10^59. Each prefix jump and rotation was compared with plain sweeps on the third
regime's period (four phases, four prefix lengths, 1 and 2 periods).

What the runs show:

1. **The end counter runs out.** For b2 it drops 3 -> 2 (at 3.09x10^54) -> 1 (3.70x10^54). At 4.80x10^54 it merges
   with the oldest segment, 1 + 290 -> 291 blocks. For b1 the end counter (124) merges the same way, 124 + 290 -> 414,
   at the same step. Nothing came near a halt.
2. **A middle collapse at 3.70x10^54, then a regular pattern.** From 1.1x10^55 on, every cycle looks the same. A
   middle segment runs out, and the low end starts again: first the 14,976-sweep period, then one of about 4.3 to
   5.1 million sweeps. The oldest segment loses 2 blocks, the next ones 9, 27, 81, ..., and the step count grows
   about 9-fold per cycle: 5.14x10^55, 3.95x10^56, 3.47x10^57, 3.12x10^58, 2.80x10^59, 2.52x10^60, 2.27x10^61,
   2.04x10^62, 1.84x10^63, 6.1x10^135, and on in the same way to 6.1x10^135.
3. **Where the runs stand.** At 6.1x10^135 steps the far end is `[0]b2_3 [241]T ...` (b1) and `[0]b2_3 [118]T ...`
   (b2). The two machines' step counts agree in all but the last few of their 136 digits. If the pattern holds, b2's oldest segment runs out
   after about 59 more cycles, near 10^192 steps, and for b1 its second segment (999 blocks at 3.3x10^120, 9 fewer per cycle) runs out first, near 10^228 (an earlier version said 10^251 from its oldest segment). These are fits, not proofs; see the next section for what those collapses do. The
   `data/b1_lean2.log` and `data/b2_lean2.log` files log these runs, and `data/b?_lean_last.txt` holds the last states.

## The exact cycle law, and the next collapses tried ahead of time (20 November 2026)

**The law.** Read the tape at the same point of each cycle (far end `[0]b2_3`). Then from one cycle to the next,
digit 1 (the oldest segment) loses exactly 2 blocks and digit j loses exactly 3^j, for j = 2, 3, ... and for every T
digit of the top part, more than 100 digits. The step count grows by a factor that tends to 9 (8.9996 to 9.0003 over
the last cycles), and one digit is born at the bottom per cycle. This is exact on every one of the 71 cycles logged
for b2 from 1.1x10^55 to 3.0x10^121 (`data/b2_lean2.log`, state lines in the project folder). The part below the top
is a ternary counter with digits of up to 10^67 blocks over a 4-digit gadget, and these do not repeat from cycle to
cycle.

**Which digit runs out first.** Digit j lasts about a_j / 3^j more cycles (a_1 / 2 for the oldest). For b2 the
oldest segment goes first (148 blocks at 3.0x10^121, so after 74 cycles, near 10^192). For b1 it is the second
segment (999 blocks at 3.3x10^120, so after 111 cycles, near 10^228), before its oldest one (269).

**Both collapses tried now.** A digit's run only enters the far end's sweeps as a number. So the collapse can be tried
ahead of time: take today's tape, set that digit to the value it will have when it runs out, and run on with the
same exact code. It is exact for that tape, and a forecast for the real one, which by then has more digits at the
bottom. `py/probe.py` did this (logs in `data/probes/`):

* **b2, oldest segment set to 0** (it reaches 0 at the `[0]b2_3` phase, since 148 is even). The empty digit is
  absorbed (`[1]Z`, then `[999]Z [5235]Z ...`). The next segment (1008 blocks) becomes the oldest. After one
  irregular stretch (no period for 3.4 million sweeps) the usual 5-carry cycle of the far end resumes:
  `[999]Z -> O -> T -> [0]b1_1 [998]T -> [0]b2_3 [996]T`. No halt. On the law above, the next collapse after that
  comes about 498 cycles later, near 10^660.
* **b1, second segment set to 0** (999 = 9 x 111, so it reaches 0 at the same phase). The empty digit counts Z, O,
  T and merges into the oldest segment (`[260]b1_1`, then `[259]b1_2 [0]b2_3 [5099]T ...`). The far end then goes
  through `[258]b1_6`, `[258]b1_2 [0]b1_1` and `[258]b1_1 [0]b2_3`, the same end-counter shapes as at 3.09x10^54. No
  halt.

So neither of the next collapses looks like a halting point. Each one hands over to a pattern that is already known.

**Toward a proof.** The cycle law and these collapses suggest the run is self-similar, but a proof is far off. A
proof needs a set of tape shapes, closed under every sweep, that covers the irregular bottom counter and every kind of
collapse. The digit model's symbolic rules don't give that set directly: rules for sweeps that reach the far end are
keyed by the whole tape. A run from 9.3x10^131 derived 304 rules and kept adding a few per cycle.

## A short rule table, and the counter sweep in Lean for every carry length (21 November 2026)

**The rules split.** The long runs derive their sweeps as window rules (`py/cdigits.py`), and the window grows with
the carry chain, so the rule count never settles. But every rule has the same shape: a stop rule, plus a chain of T
digits whose treatment does not depend on how many there are. `py/ruletable.py` dumps the rules of a run and checks
this for each one (`data/rule_table_b1.txt`, `data/rule_table_b2.txt`; about 295 rules over one cycle from
7x10^175, and the same table for both machines):

* **The generic rule** (stop on Z or O, all walls Z, O, T). The T digits of the chain become Z digits with the same
  runs. The top one loses 1 block if the stop is Z, or 2 if it is O. The stop digit goes up by one and the end run
  gains 2. Steps: 12 per block and 16 per chain digit, plus 12 per end-run block and 20 (Z) or 18 (O). Every one of
  these rules fits, for chain lengths 0 to 14.
* **Three borrows.** When the top chain digit has too few blocks to give, the stop turns into an odd wall instead:
  Z over a T digit with 0 blocks gives `b1_1`, O over 0 blocks gives `b2_2`, and O over 1 block gives `b3_5`. This is
  how the collapses start.
* **The odd-wall cascades.** Each odd wall is then a stop of its own, again with a chain of any length, and walks
  through a fixed list before it merges back into the counter: `b2_2 -> b1_1 -> b1_2 b2_3 -> b1_6 -> b1_2 b1_1 ->
  b1_1 b2_3 -> b1_2 b1_2 -> (merged)`, and `b3_5 -> b3_1 b1_1 -> b5_3 -> b1_7 -> b1_1`. Two of these steps also
  change the end gadget (end `E` to `E0`), with 10 steps per chain block instead of 12.
* **The end rule.** With end `E0` the bottom digit splits and a new digit is born there (`Z -> Z O`), once per cycle.

So the sweeps form a finite set of rules on lists of digits, with runs and chain lengths as parameters: about 20
stop rules besides the generic two.

**The generic sweep, proved for every carry length.** `lean/Chain.lean` proves the generic rule on the machine
itself, for every list of carry digits and all run lengths (theorems `sweepZ` and `sweepO`). The sweep is cut at
the digit boundaries into six pieces, each proved by the symbolic prover for all lengths: leaving the sample,
crossing one T digit (4r+6 steps), the stop on Z or O, crossing back over one digit (8r+10), and the return to the
next sample. Two induction theorems over the list of digits (`fwdChain`, `retChain`) put them together. The twin
has the same file with its states renamed. Before this, only sweeps with a fixed window had Lean proofs
(`lean/Digits.lean`).

**What a no-halt proof still needs.** The same treatment for the other stop rules (the borrows, the cascades and the
end rule: each is a fixed window over the stop plus the chain lemmas already proved), and then an invariant: a
description of the reachable digit lists, closed under all of these rules, that never asks for a rule outside the
table. The runs show the tape staying in this shape through all the collapses seen so far, but it is not shown yet
that a collapse can never meet another one in a way the table does not cover. That closure is the open step.

## Cache file for lean.py, and b2 to 4.96x10^137 (21 November 2026)

`py/lean.py` keeps the periods it has learned in a file when `LCACHE_FILE` is set (`PYTHONHASHSEED` must be the
same in every run). Learning a period of 4 to 5 million sweeps costs about an hour, and without the file every new
run learned its periods again. With it, the twin `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---` was run two more cycles,
to 4.96·10^137 steps, with no halt (its README, section of 21 November). b1 was not run today; its next deciding
event, the second segment running out near 10^228, is unchanged.

## Through the oldest-segment collapse of the twin, to 6.5x10^197 (22 November 2026)

Both runs went on with `py/lean.py run` from 3.0x10^121 steps without a halt: b1 to 6.5x10^197 and the twin
`1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---` to 7.2x10^196 (`data/b1_lean4.log`, `data/b2_lean4.log`). In the twin
the oldest segment ran out near 3.6x10^192, as forecast. The far end went through `[0]b1_1 [0]Z ...`,
`[0]O [0]b1_1 ...` and `[0]b1_2 [336]T ...`, the empty digit was absorbed, and the next segment (335 blocks)
became the oldest (`[335]Z`, `[335]O`, `[335]T`). The usual `[0]b2_3` cycle was back by 1.2x10^194. This is what
the ahead-of-time probe showed (section of 20 November). b1's next event, its second segment running out, is still
forecast near 10^228.

## Through b1's second-segment collapse, to 3.07x10^228 (23 November 2026)

Both runs went on without a halt: b1 to 3.07x10^228 and the twin to 2.0x10^229 (`data/b1_lean5.log`,
`data/b2_lean5.log`, which continue `data/b?_lean4.log`). Both runs stopped once when the shared folder holding
their checkpoints failed, and they restart from the last checkpoints saved, at 3.06x10^225 (b1) and 2.75x10^226
(b2); the logs mark the place. In b1 the second segment ran out near 1.85x10^228, as forecast (section of
20 November). The empty digit went through `[0]b2_3 [47]T [0]Z`, `[0]O` and `[0]T`, then sat under the 48-block
top digit as `[48]Z [0]Z`, `[48]Z [0]O` and `[48]Z [0]T`, and was absorbed at 3.07x10^228, leaving
`[48]b1_1 [2239]T ...` with one segment fewer. No halt, and no new kind of wall.

## On to 1.2x10^260 steps, and learns that survive a restart (29 November to 2 December 2026)

The runs now go on as restartable jobs of the project's long-run tool, resumed from the checkpoints at 9.6x10^235.
Both reached a period of the low system that takes longer to learn than one chunk of the tool (about 110 minutes):
b1 near 5.1x10^241 and the twin at its start. `py/lean.py` saved nothing while it learned, so each chunk began the
learn again from the start. Now, when it is given an output file, a learn in progress is saved every `LEARN_CK`
seconds (`OUT.learn`, tagged by the sweep count of the state saved with it) and resumed from there. A learn
interrupted half way and resumed gives the same period, state and step count as one run straight through. Both runs
went on without a halt: b1 to 1.2x10^260 and the twin to 5.7x10^259 (`data/b1_lean6.log`, `data/b2_lean6.log`:
the program output of each chunk, the last 64 KB of it; the tool keeps the output of the last 20 chunks only, so
the logs skip the chunks of 29 November to 1 December). At 7.4x10^259 the b1 job stopped with an error, not a
halt: a period from the cache file named a wall (`b1_2`) that the new process had not parsed yet. A sweep now
registers such a wall and tries again (1 December).

## Where a halt could come from: one collapse at a time (3 December 2026)

Result: **a collapse ends back in plain Z, O and T digits whenever the digits next to it have 6 or more blocks, and
it can halt only when the digit just beyond it has 5 blocks or fewer.** Both kinds were checked on the machine
itself. In the runs so far the closest call was b1's collapse at 2.2x10^228, with 47 blocks next to it.

**The collapse as a small system.** A collapse starts when the carry reaches a Z or O digit k and the top T digit of
the chain in front of it (digit k-1) has too few blocks to give: none, or 1 when digit k is an O. Odd walls then sit
at digit k, and every later carry that gets that far stops there until they are plain digits again. Between two such
carries, the digits below k run through their counter and come back to all T. Only these carries take blocks from
digit k-1. So the collapse depends only on the run t of digit k-1 and on digits k, k+1, ...; the digits below enter
only as long runs. `py/cascade.py local` runs this system with the machine's own sweeps (`py/cdigits.py`, symbolic
runs of the machine) for 5,808 starts. The starts are: t = 0, 1 or 2; digit k a Z or an O with run v0 (0 to 6, or
large); then two more digits (Z, O, T or the end) with runs v1 and v2 (small or large). The output is
`data/cascades_b1.txt` and `data/cascades_b2.txt`, the same for both machines:

* With v0 at least 6 and v1, v2 large, all 156 starts end in Z, O and T digits again, after 1 to 13 carries.
* 301 starts halt. Each one has v0 = 0, 1 or 2, or v0 = 3 to 5 with digit k+1 a T of no blocks. For example, take
  the digits T[20] T[15] T[0] Z[1] O[30] T[40], counted from the head. The machine halts after 27,276 steps. With
  Z[9] in place of Z[1], it runs on past 3x10^8 steps.
* `py/cascade.py check` builds tapes from 34 sampled starts, with runs of a few hundred blocks in place of the large
  ones, and runs the mirror machine on them directly, with no model. Every halting start halted, and every absorbed
  one ran 5x10^7 steps without halting. No mismatch for either machine.

**How close the runs came.** The collapses deep in the list come from the cycle law: per cycle, the oldest digit
loses 2 blocks and digit j loses 3^j. Fed the state at 6.1x10^135, the law (`py/cascade.py forecast`) gives b1's
second-segment collapse 97 cycles later, with 47 blocks left in the oldest digit next to it. The logged states near
2.2x10^228 show the same 47. That is far from 5, but not astronomically far. Fed the states at 9.6x10^235, the law
puts the next collapses at the far end of the list, the oldest digit running out: for the twin after 120 cycles
(near 10^350 steps), for b1 after 1,131 (near 10^1315). Collapses at the far end were already passed twice without a
halt (the twin's oldest segment, b1's end counter). The forecast leaves out the few blocks a collapse adds when it
merges digits, so it is a guide, not a proof.

**For the Lean proof.** Two things are left. First (done on 4 December, see "Past b5_3" below), the steps of these
collapses (large runs) are all in the Lean rule table, except one wall: b5_3 followed by a Z, a T or the end. There the carry runs on past b5_3, through T
digits, to the next stop, so it needs a second carry chain in `py/stops_lean.py`, not just one more stop shape.
Second, the closed set needs a bound that keeps small runs away from collapses. That is the arithmetic of the cycle
law. The rule shapes alone cannot give it.

The runs go on: b1 at 1.18x10^261 and the twin at 8.5x10^260 steps, no halt (`data/b1_lean6.log`,
`data/b2_lean6.log`, with the chunks of 2 and 3 December added).

## Past b5_3: the last missing collapse steps, in Lean (4 December 2026)

Result: **every step of the collapses with large runs is now a rule of the Lean table**, for both machines
(`py/cascade.py local`: "steps missing from the Lean table ... none").

When the wall b5_3 follows the top T digit, the machine crosses it like a T digit and the carry goes on. Two
pieces, proved by the symbolic prover for all run lengths, carry this:

* `fwdB53`: forward over b5_3 and its `w` blocks, 4w + 8 steps, the same shape a T digit leaves;
* `retB53`: back over b5_3 and the top T digit (`s + 1` blocks), 8s + 8w + 30 steps; the top digit becomes a Z
  digit with all its blocks, and b5_3 becomes b1_7.

`b53Gen` (hand-written in `py/stops_lean.lean.in`) chains them with `fwdChain` and `retChain`: whatever stop piece
works after a list `tops` of T digits works after the top digit, b5_3, any list `rs2` of T digits and `tops`.
Through `sweepGen` that gives the sweep for every two lists of carry digits, `rs` before b5_3 and `rs2` after it:
`sweep_b5_3_chain_W` (top `t + 1`) and `sweep_b5_3_chainB_W` (a borrow) for W = Z, O and the end. The stops right
after b5_3 (a Z, a T digit with no block, the end) are 5 more symbolic pieces. In digit lists, for example:

    E[z] T..T[rs] T[s+1] b5_3[w] T..T[rs2] T[t+1] Z[v] ...
      -> E[z+2] Z..Z[rs] Z[s+1] b1_7[w] Z..Z[rs2] Z[t] O[v] ...     in 12z + cost rs + cost rs2 + 12s + 12t + 12w + 96 steps

`py/dsweep_lean.py` now reads theorems with two lists of carry digits and cuts `0 (0010)^n` (lemma `rep_0_0010`);
`Sw` has 120 rules (was 106). The rules still match the direct run from blank tape (3x10^6 steps, both machines),
and all Lean files of both machines build.

What is left for a proof is the arithmetic: a closed set of digit lists that keeps 5 or fewer blocks away from
every collapse. The steps still missing from the table all come from starts with 5 or fewer blocks next to the
collapse.

## The margin of a collapse is a conserved quantity (4 December 2026)

Result: **the run next to a collapse is fixed long before the collapse, by one pair of neighbouring digits.** Whether
it can ever be 5 or fewer is the part of the problem that looks Collatz-like; it is written down as open below.

**The identity.** Under the cycle law, digit j (counted from the far end, the oldest is j = 0) loses 3^(j+1) blocks
per cycle, and the oldest loses 2. Take two neighbours, a_(j-1) and a_j, and set

    D_j = a_(j-1) - a_j / 3        (j >= 2)        E = a_0 - 2 a_1 / 9        (the oldest pair)

While both drain, D_j does not change (both lose the same amount per cycle once a_j is divided by 3). When an older
digit runs out, both move one place towards the far end and both drains divide by 3, so D_j still does not change.
Digit j runs out before its far neighbour exactly when D_j > 0, and at that moment the neighbour holds D_j blocks.
So **the margin of a middle collapse is D_j**, fixed since the two digits became neighbours. When digit j runs out,
its two pairs join: the new pair has D_j + D_(j+1), plus the few blocks the collapse itself adds. *(Corrected on 5
December 2026: the two neighbours of the digit that runs out merge into one digit, so the margins after the first
collapse of a pair are not sums of D's. See "Every future collapse of today's digits" below.)* For the oldest pair
the same holds with E. This explains the 47 of b1's collapse at 2.2x10^228: E = 241 - 2 x 873 / 9 = 47 at 6.1x10^135
steps, 10^93 steps earlier.

**What the logged states show** (`python3 py/cascade.py pairs b1|b2 data/b1_lean_last.txt`, the last full state
line of each machine, near 6.1x10^135 and 5.0x10^137 steps):

* The 24 oldest pairs of T digits that no collapse has touched have exactly D = -(3^m + 18), m going up by one per
  digit. The same numbers in both machines. These pairs can never collapse in the middle: D is negative, the
  newer digit outlives the older one.
* Exactly three pairs have D > 0, the same in both machines: 2.1x10^27 to 9.7x10^27. They are left over from earlier
  collapses. They will collapse in the middle, with a margin of about 10^27 blocks, nowhere near 5.
* The oldest pair: E = 47 in b1 (the collapse already passed), E = -76 in the twin (its oldest digit runs out first).
* Run forward with the law, after those events the oldest pair settles to a_1 / a_0 = 7.5, so E is about -0.67 a_0:
  from then on the oldest digit always runs out first, and only far-end collapses happen there (the twin's next one
  was tried ahead of time, previous section).

**What is still open** *(superseded on 5 December 2026 by the exact itinerary in the next section but one)*. A halt
needs a margin of 5 or fewer. Every margin is a D, or a sum of neighbouring D's plus
the few blocks each collapse adds. Fresh pairs come with D = -(3^m + 18), negative and huge; positive D's appear
only through collapses, and the ones seen are about 10^27. For a margin of 5 or fewer, numbers of that size would
have to cancel to within 5. Ruling this out for all time needs an exact account of every collapse's added blocks and
of the order in which digits run out, an itinerary decided by comparing huge numbers, much like the parity sequence
of a Collatz orbit. No local argument closes it: the cascade rules are all proved, and so is the identity above, but
the global bound is a statement about this itinerary. Heuristically the chance of a near-cancellation falls like
5 / 10^27 per collapse and keeps falling, so a halt is very unlikely, but that is not a proof.

## The twin's next collapse, tried ahead of time; the long runs stopped (4 December 2026)

Result: **the twin's next collapse, the oldest digit running out, passes without a halt** on today's tape. The long
runs stopped at 2.6x10^261 (b1) and 2.0x10^261 (twin) steps, with no halt. Their checkpoints are kept, and `retry`
resumes them.

**Why stop.** The machine can halt only at a collapse (previous section). Both runs advance about one decade of steps
per 60 hours of one core, so reaching the next forecast collapse would take months (twin, near 10^350) or years
(b1, near 10^1315).

**The twin's collapse, fast.** `py/probe_far.py` takes the job's checkpoint at 2.0x10^261 steps (far end
`[0]b1_1 [188]O [2585]Z ...`) and sets the oldest digit to 2 blocks. That keeps its parity, so it runs out at the
same phase as on the real tape. Before each carry to the far end, the probe sets the digits between the oldest one and
the low system to T. Then the next carry out of the low system reaches the far end within minutes. The far end
sees the same arrivals as it would after a full counter cycle; only the middle digits lose blocks sooner. The log is
`data/probes/b2_far_collapse_2e261.log`. In 30 carries to the far end:

1. The oldest digit becomes `[2]T`, then `[0]b2_3 [0]Z`, then `[0]b2_3 [0]T`, and is absorbed: `[1]Z [2580]Z ...`.
2. The left-over end counter goes round once more (`[1]O`, `[1]T`, `[0]b1_1 [0]Z`, `[0]O [0]b1_1`,
   `[0]b1_1 [0]T`, `[0]b1_2`) and merges. The far end is then plain: `[2573]Z [14354]Z ...`, one digit fewer.
3. The new oldest digit goes `[2573]Z -> O -> T` with 1 or 2 blocks taken from the next one each time: the usual
   far-end cycle.

No step came near a halt. The twin passed this kind of collapse at about 10^192 too (an earlier probe, then the
run). The next one is the new oldest digit, 2,573 blocks, which by the cycle law runs out about 1,290 cycles later.

## Every future collapse of today's digits, by arithmetic (5 December 2026)

Result: **none of the next 219 (b1) and 217 (twin) collapses comes within 5 blocks.** These are all the collapses of
the digits on the tape today, until the last of them is gone some 10^106 cycles from now. 214 and 209 of them happen
at the far end, and there the digit that becomes the oldest always has at least 3,060 (b1) and 1,743 (twin) blocks.
5 and 8 happen in the middle. Their margins are 47 (b1's collapse at 2.2x10^228, already passed), then 2.1x10^27,
1.0x10^28, 1.2x10^28 and 1.2x10^28 (both machines), and 2.6x10^97 to 3.4x10^97 (twin only). This needs only the
cycle law. It runs no sweep of the machine.

**The model.** At the start of a cycle (far end `[0]b2_3`), digit j holds a_j blocks and loses drain(j) per cycle,
with drain(0) = 2 and drain(j) = 3^(j+1). The only exceptions are the dozen digits of the low system at the bottom.
So a_j / drain(j) is the digit's remaining lifetime in cycles, and the smallest lifetime runs out first.

* **The oldest digit runs out (a far-end collapse).** Every newer digit moves one place towards the far end, so its
  lifetime triples. The new oldest drains 2 per cycle instead of 9.
* **Any other digit k runs out (a middle collapse).** Its margin is the run of its older neighbour at that moment.
  This is the number `py/cascade.py` compares with 5. Then the two neighbours merge into one digit: a_(k-1) +
  a_(k+1), less a few blocks, at place k-1. Every newer digit moves two places, so its lifetime grows 9-fold.

The 4 December section assumed the dead digit just drops out, so the pairs on both sides join: D_j + D_(j+1). That
is right for the first collapse of a pair, but the runs show the merge instead. At the middle collapse at 2.06x10^35,
473,513,913 and 2,841,083,638 blocks became 3,314,597,534. At b1's collapse at 2.2x10^228, the oldest digit (47)
absorbed the third one, and the fourth went from place 3 (drain 81) to place 1 (drain 9). So, for example, the
collapse after D_51's has a margin of 1.18x10^28, not D_53 = 9.65x10^27.

**Checks** (`python3 py/margins.py check b1|b2`, all exact unless stated):

* Run from the full state at 6.1x10^135 (b1) and 5.0x10^137 (twin) steps, the model gives every one of the 130
  checked digits of the state 94 and 95 cycles later (3.06x10^225 and 2.75x10^226). For the twin this passes its
  far-end collapse at 1.0x10^192, where the newer digits lose 4/3 of a cycle's drain to the far end's transient.
* From 3.06x10^225, b1's first collapse is digit 1 at cycle 3 with margin 47, as in the run. 15 cycles on, the
  model's digits 1-4 equal the logged `[0]b2_3` tape at 8.64x10^236 steps (13230, 59427, 237384, 889353). The merged
  oldest digit has 2264 blocks in the model and 2260 in the run: the merge took 4 blocks.
* The long runs' last checkpoints (2.6x10^261 and 2.0x10^261 steps, mid-cycle) agree with the model on 221 and 224
  digits, to within one cycle's drain.

**The itinerary** (`python3 py/margins.py itinerary b1|b2`, full output in `data/margins_b1.txt` and
`data/margins_b2.txt`). Steps are given as about 10^(log T0 + 0.954 t), a rough guide. b1, from 3.06x10^225 steps:

| # | cycles from now | ~steps | kind | margin |
|---|---|---|---|---|
| 1 | 3 | 10^228 | middle, digit 1 | 47 (passed) |
| 2 | 1,145 | 10^1318 | far end | new oldest 3,060 |
| 3-13 | 2,672 to 3.6x10^8 | | far end, each about 3 times later | new oldest 15,162 and up |
| 14, 15, 17 | 1.36x10^9 to 3.5x10^9 | | middle, place 36-37 | 2.1x10^27, 1.2x10^28, 1.2x10^28 |
| 20 | 4.4x10^10 | | middle, place 34 | 1.0x10^28 |
| the other 199 | to 4.2x10^106 | | far end | |

The twin's list is the same from collapse 18 on. Before that it has six far-end collapses (the first at 130 cycles,
near 10^350 steps) and four middle collapses about 190 places down, with margins near 3x10^97. Those four are left
over from its far-end collapse at 10^192: that collapse tripled the lifetimes of the digits born before it, so
digits born after it run out sooner than their older neighbours.

**What is not covered.**

1. *Digits born later.* They never change the drains of older digits. When one runs out, it merges its older
   neighbour with the next newborn, which only makes that neighbour larger, so today's itinerary stands. Each newborn
   comes out of the low system with a lifetime of 1,489 to 1,497 cycles in the logged states
   (`py/margins.py lifetimes` shows them). In b1 at 2.6x10^261, digits 216-232 have about 13,300 (multiplied by 9 at the
   47-block collapse) and digits 234-268 about 1,460-1,497. So newborns run out before the digits above them, in the
   middle. During the first 10^9 cycles these collapses are more than 200 places from the far end, where a cycle of
   lifetime is 3^200 = 10^95 blocks. A margin of 5 would need two lifetimes to agree to about 95 decimal places.
   That is not ruled out, but only the exact newborn values could rule it out.
2. *The far-end collapses.* All of them are the same local event: the oldest digit runs out beside the far-end walls,
   with at least 1,743 blocks in the next digit. The twin passed one at 1.0x10^192, and the probe of 4 December
   another. In both, the oldest digit was even at `[0]b2_3`. *(7 December 2026: the odd case passes too, see the next
   section.)*
3. *The two constants.* The blocks a merge takes (4) and a far-end collapse takes (6) were each measured once. They
   matter only for margins of a few blocks, and every margin above is at least 47.

## The odd far-end collapse, tried ahead of time (7 December 2026)

Result: **a far-end collapse with the oldest digit odd passes without a halt too**, both for 1 and for 3 blocks. With
the even case of 4 December, both parities of the one local event behind all ~210 far-end collapses per machine have
now been run on the machine's own sweeps.

`py/lrprobe.py` is `py/probe_far.py` as a restartable longrun job (state saved every 5 minutes, also inside an
arrival). It starts from the twin's checkpoint at 2.0x10^261 steps (far end `[0]b1_1 [188]O [2585]Z ...`), sets the
oldest digit to K blocks, and lets the next carries reach the far end quickly, as before. Logs:
`data/probes/b2_far_collapse_odd_K1.log` and `..._K3.log`. Both runs go the same way, about 25 arrivals in all:

1. The odd digit runs out (`[0]b1_1 [1]T`), and the far end shows walls not seen in the even case: `[0]b2_5`, then
   `[0]b2_1 [0]b1_1`, then `[0]b4_3`, each for three arrivals while the next digit counts Z, O, T.
2. The left-over end counter goes round once more (`[0]Z`, `[0]O`, `[0]T`) and is absorbed. The far end is then
   plain: `[2578]Z [14361]Z ...` (K = 1) and `[2569]Z [14361]Z ...` (K = 3), one digit fewer.
3. The usual cycle resumes. For K = 1 the probe reached `[0]b1_1 [2577]Z` and `[0]b2_3 [2575]O`.

The digit that became the oldest lost 7 (K = 1) or 16 (K = 3) blocks on the way, against 12 in the even probe. The
smallest run next to any carry was the new oldest digit's 2,569 blocks, so no step came near a halt. The jobs were
stopped after 21 and 25 arrivals.

## Uncapped jumps: from 2x10^261 to 5x10^262 in one chunk (14 December 2026)

Result: **the long runs go on again, about 40 times faster than before.** Both reached 5.03x10^262 steps in their
first 110-minute chunk (b1 from 2.6x10^261, the twin from 2.0x10^261), with no halt. Before, a decade took about 60
hours of one core.

**Why the runs were slow.** `max_jump` in `py/lean.py` doubles the number of periods until the jump is not allowed.
A loop guard stopped the doubling at 2^400 periods, and every jump then took 2^401 - 1 periods (the logs show 1,689
equal jumps in a row). The true limit, the carry out of the counter U, was about 7.6x10^124 periods at 2x10^261, so
each capped jump did about 1/25,000 of a counter cycle. The guard is now 3^(digits of U + 1) / E, past any carry out
of U. Splitting a jump of K periods into two jumps of K1 and K - K1 periods gives the same state and steps (checked on
20 random splits of jumps up to the true limit at 2x10^261).

**The carry through every digit.** At the end of a counter cycle the whole counter is T, and the carry out runs
through all 270 digits to the far end. `py/digits.py` took 190 s for that one symbolic sweep. `py/lean.py` now hands
any sweep whose carry chain has at least `LSPLICE` = 40 T digits to `splice` of the new `py/boacc.py`: it sweeps a
few short cuts of the chain and checks that they agree before filling in the rest. It took 0.01 s and gave the same
state and step count as the full sweep.

**What is slow now.** After each such carry the low system leaves its cycle and is learned again (Brent's search):
at 5.58x10^261 that took about 12.5 million sweeps, about 80 minutes, for the twin's period of 4,257,468 sweeps.
Then 44 jumps took both machines to 5.03x10^262. So a counter cycle is about one decade here, and costs about one
learn. At that rate the twin's forecast far-end collapse near 10^350 is about 5 to 6 days of one core away.

**`py/boacc.py`.** It is the exact accelerator of the c folder (`oacc.py`) ported to this folder's counter rule
(measured, and checked on random blocks: `boacc.py rule`), with closed-form jumps of the 36-sweep gadget loop at the
bottom (checked against plain sweeps: `boacc.py test`). It jumps about 94% of the sweeps, but that alone does not move
the step count, because the low system is a nested counter whose levels drain and re-form. Its splice is what
`lean.py` uses.

**Smaller cache files.** The learned periods are saved with their step bases as differences in an int64 array:
the cache of three periods went from 296 MB to 158 MB, and old cache files still load.

The jobs `1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA----lean-run` and
`1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC----lean-run3` of the long-run tool run on from these checkpoints.

## The twin passes its far-end collapse at 2x10^350 (20 December 2026)

Result: **the twin passed its forecast collapse with no halt, exactly as forecast.** The run went on from 5.0x10^262
(previous section) to 6.9x10^351 steps. Its oldest digit ran out at 2.1x10^350 (far end `[0]b2_3 [0]Z`), and the
left-over end counter went round once more (`[1]Z`, `[1]O`, `[1]T`, `[0]b1_1 [0]Z`, `[0]O [0]b1_1`,
`[0]b1_1 [0]T`, `[0]b1_2`) and merged by 2.0x10^351: the same sequence as the probe of 4 December. The new oldest
digit had 1,743 blocks, the number `data/margins_b2.txt` gives for collapse 1 (forecast at 10^350.5). The next
collapse of either machine is at the far end near 10^1179 (twin) or 10^1318 (b1), about 70 and 90 days of one core
away, so both long-run jobs are stopped (twin at 6.9x10^351, b1 at 1.9x10^271). On the way, `py/lean.py` crashed at
1.7x10^308 when it printed the step count as a float; it now formats step counts exactly.

## One engine for both machines, from blank tape to 10^2336 and 10^2607 (25 December 2026)

Result: **no halt in the first 10^2336 steps (b1) and 10^2607 steps (the twin)**, exact step counts included. One
program, `py/carries.py`, runs both machines from blank tape. It uses nothing but the 120 digit-list rules proved in
`lean/Dsweep.lean`, so every move is a composition of proved sweeps; the program that composes them is trusted, not
proved. Each run took about 36 minutes of one core. The older engine needed 60 hours for one power of ten near 10^260.

**How it works.**

1. *Single sweeps as rules.* A rule of the table is read as: guards on the runs, new runs that are a constant plus
   old runs, and a step count linear in the runs.
2. *Excursions.* An excursion of the first k digits is everything that happens until a sweep needs digit k + 1. It is
   built from excursions of the first k - 1 digits and the single sweeps between them, and it is kept: it holds for
   every tape with the same walls that meets its guards.
3. *Carries.* Beyond digit 13 the digits are a plain ternary counter fed by carries. When the low part comes back to a
   state where the composed rule of its last M carries applies again (M is about 4,400 to 4,700 in the logged cases), that rule is applied as often as its guards
   allow, in closed form. This replaces the learned periods of 4 to 5 million sweeps of `py/lean.py`.

**Checks.**

* `check`: the same digits, steps and sweep counts as single sweeps at 800 stops in the first 60,000 sweeps from blank
  tape, and again over 40,000 sweeps from the states at 10^136 (b1) and 10^138 (twin).
* `goto`: from blank tape it lands exactly on the states saved by the older engine at 6.1x10^135 and 2.6x10^261 steps
  (b1), and at 5.0x10^137 and 2.0x10^261 steps (twin): every digit and the step count are the same.

**The forecast collapses.** Both runs are past the next far-end collapse that `py/margins.py` forecast (near 10^1318 for b1 with
a new oldest digit of 3,060 blocks, near 10^1179 for the twin with 4,015). At the end the oldest digit holds 910 blocks (b1) and 1,011 (twin). The
forecast start values, less 2 blocks per cycle, give 925 and 1,021. So the collapses came where the
drain law puts them. The next ones are forecast near 10^2775 (b1) and 10^3092 (twin).

**Where it slows down.** The last half of each run gained little or nothing: after some collapses the low part takes more carries to
repeat than the engine waits for with 13 low digits. A larger `LOW` or a second level of cycles would be the next step.

A deeper run does not show that the machines never halt. It only moves the open collapses (see "Every future collapse
of today's digits") further out.

```sh
python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/carries.py b1 check      # 1 minute
python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/carries.py b1 goto       # 3 minutes
python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/carries.py b1 run 1600 --ck FILE.json
```

## The other stop rules, in Lean for every carry length (25 November 2026)

`lean/Chain.lean` covered the sweeps whose carry stops on a Z or an O digit after a top T digit with at least one
block. `lean/Stops.lean` (generated by `py/stops_lean.py b1`, `b2` for the twin) proves the rest of the stop parts
in the rule table that keep the far end as it is: the odd walls b1_1, b2_2, b1_6, b1_7 and b3_5, the pairs of walls
(b1_1 b1_2), (b1_2 b1_2), (b1_1 b3_1) and (b5_3 O), and Z and O again, each with its runs as variables. For each of
these 11 stop parts it proves the sweep for every chain of T digits in front of it. A chain is either empty, or
`[0]`, or `rs ++ [s + 1]`, or `rs ++ [r, 0]` (a borrow: the top T digit has no block left), so these four cover all
chains:

* `bottom_W`: no T digit, one symbolic run from the sample to the next one, for all run lengths;
* `bottomT0_W`: a borrow at the bottom, also one symbolic run;
* `sweep_W` and `borrow_W`: the stop piece (`stopW_W`, `borrowW_W`, proved by the symbolic prover) and a new
  generic theorem, `sweepGen`. It says that any stop piece which returns to the boundary where the way back
  starts, whatever lies behind the head, gives the whole sweep for every list `rs` of T digits in front of it. The T
  digits of `rs` become Z digits with the same runs and the end run gains 2 blocks.

That makes 44 pieces and 22 sweep theorems in each folder, all checked by Lean 4 with no `sorry`. The stop rules
that are still missing are the ones that change the far end (the rules from E to E0 and back, with 10 steps per
block). Even with all the stop rules proved, a non-halting proof would still need the closure step: an invariant
set of tapes that every sweep maps back into itself.

## The far end too: every stop rule of the table in Lean (28 November 2026)

The last stop rules missing from Lean were the ones that change the far end. They are now in `lean/Stops.lean`:

* **E to E0.** When the carry stops on the pair (b2_3 b1_2) or (b2_3 b1_1), the head goes back over the chain in 6
  steps per block instead of 8 (`retE`), and the sweep ends at the other kind of sample, E0
  (`0^inf A> 0 0 0 0 1 (0001)^(z+1)`), with the T digits turned into Z digits as usual (`endE0`). A second generic
  theorem, `sweepGenE0`, does for these stops what `sweepGen` does for the others: `bottomE_W`, `sweepE_W` and
  `sweepE0top_W` cover every chain of T digits, in 10 steps per block and 14 per carry digit.
* **E0 to E.** From any E0 sample, whatever the rest of the tape, the next sample comes 8 steps later, and it is an
  E sample in which the old end run has become an O digit (`e0toE`). The E0 end never lasts beyond one sweep.

With `lean/Chain.lean`, every stop part in the rule table is now proved for every carry length and all run lengths:
53 symbolic pieces and 26 sweep theorems per folder, and Lean 4 checks them with no `sorry`. Each theorem is a fact
about the machine itself. Two things are still missing for a non-halting proof. The first is the closure step: a set
of tapes, written with these digits, that every sweep maps back into itself. The second is that set's own ways of
breaking down, which are the collapses that the runs pass one after another.

## Sweeps on digit lists, and no halt as a statement about digit lists (28 November 2026)

The sweep theorems of `lean/Stops.lean` are stated on tapes. `lean/Dsweep.lean` (generated by `py/dsweep_lean.py
b1`, `b2` for the twin) restates them on lists of digits, so that the rest of a proof never has to look at cells. A
digit `(w, r)` is a wall `w` and then `r` blocks `0001`, where the wall `blk a b` is `0^b 1^a` and `O` is `0101`.
A sample is the head in state A at the left end, in front of a list of digits, the nearest first; the first digit
is the end, `blk 1 2` (E) or `blk 1 4` (E0). Z is `blk 1 5` and T is `blk 3 3`.

* **106 digit rules.** Each sweep theorem gives one rule on digit lists, or a few when the cut of its result into
  digits depends on a run: a run of blocks next to a 1 or to leftover 0s is cut differently when it is 0, 1 or
  more, and leftover 0s join the first wall of the rest of the tape. For example `sweep_b1_1` splits into the case
  where the top T digit had 1 block (the stop becomes the wall `b2_5`) and the case where it had more (`Z`, `b2_3`,
  `b1_2`). The cuts are made by the script and each one is checked by Lean: the two lists' tapes equal the
  theorem's tapes (`d_*`, 106 theorems).
* **The right end.** Early in the run the carry sometimes stops on a wall with no run at the very end of the list
  (`b1_1`, `b1_2`, `b2_5`, `b1_1 b2_1`, and after E0 `b2_3`, `b4_3`), or passes every digit and reaches the blank
  tape. `lean/Stops.lean` proves these sweeps too, with the blank tape in place of the rest of the tape (26 more
  pieces), and they give 30 of the 106 rules.
* **The relation `Sw d n d'`** has one constructor per rule, and `Sw.sound` proves that `steps n` takes the sample
  of `d` to the sample of `d'`.
* **The first sample.** `first_sample`: from blank tape, 8 steps reach the sample of `D0 = [(E, 0), (b1_1, 0)]`
  (the twin: 3 steps, `D0 = [(E, 0)]`), by a kernel computation.
* **`no_halt_of_closed_D0`.** If a set of digit lists holds `D0`, and from each of its members some rule leads back
  into the set, the machine does not halt from blank tape. The only axioms used are `propext` and `Quot.sound`.

**The rules match the exact run.** `py/dsweep_check.py` matches the same rules in Python and compares them with the
exact sweeps of `py/cdigits.py`: 2,000 sweeps from each of the 712 states logged by the lean accelerator of b1
between 2.7x10^125 and 9.6x10^235 steps, 1,424,000 sweeps in all. Every one is matched by a rule, with the same next
list and the same step count. `python3 py/dsweep_check.py b1 --blank N` runs the machine directly from blank tape
and checks every pair of consecutive samples, from `D0` on, against the rules: to 10^9 steps all 151,146 sweeps of b1 and all 150,923 of the twin are matched, with the same next list and step count (33 and 28 of the 106 rules occur).

**What is still missing: the closed set.** Some rules produce walls that no rule handles: `b2_5` and `b5_5` when the
top T digit under a stop on `b1_1`, `(b1_1 b1_2)` or `(b1_1 b3_1)` has exactly one block, `b4_2` after a borrow
under `(b1_1 b3_1)`, `b2_4` or `b3_7` when the run between `b5_3` and `O` is 0 or 1, and the end walls `b4_5`,
`b3_2`, `b2_1` once they are no longer at the end. A closed set has to show that these cases never come up, which
needs facts about the runs of neighbouring digits, not only about the walls.

## The whole run as a list of gaps, and 10^2300 and 10^2500 steps in Lean (27 December 2026)

**Lean, with compiled code: no halt in the first 10^2300 steps for this machine and in the first 10^2500 steps for its twin `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---`.**
Until now Lean had 10^7 steps. The programs behind the older bounds (10^2336 and 10^2607 steps) go slightly further, but they are not proved. Both machines stay open.

**One list for everything.** Take the visits at which the head reaches a new cell at the left end in state A with the first 1 two cells away. The tape is then a row of single
ones separated by gaps of zeros, and the list of gaps is the whole state of the machine: a run of gaps 3 is a counter digit's run of blocks. Between two visits the head makes one *pass*: in through the list, a turn, and back.

| the pass meets | what becomes of it |
|---|---|
| 3 | stays; the pass goes on |
| 0 | goes away, and the pass goes on. If it comes back as kind S, the next gap gains 2 and the kind becomes F. If it comes back as F, the kind becomes S |
| 1, s | becomes 0, s − 1; the pass turns (kind S) |
| 2, s | becomes s + 1; the pass turns (kind S) |
| 4 or more | g becomes 1, g − 4; the pass turns (kind S) |
| the end | a gap 1 is added; the pass turns (kind S) |

A pass of kind S puts a 3 in front of the list, one of kind F puts 1, 1 there. **The machine halts exactly when, behind leading gaps 3 and 0, the list goes on with `1, 0`.**
`py/gapcycles.py check` compares the rules with the machine on 25,584 short lists, 1,068 of which halt.

**The passes nest.** Three passes over `1, 1, 3^m, z` are one pass over z and use up one of the m gaps 3. So the many passes up to the next one of kind F cost about as many
operations as the list has entries.

**The front comes back.** Kind F comes often, because the front of the list is a small machine of its own. But that front returns to itself. The shortest cycle is `1^2 3^7 5 3^22 2^2`: while the rest of the list takes one
pass, the run of gaps 3 between front and rest gains 18. Longer cycles contain shorter ones:

| leaps in the cycle | passes over the rest | gaps 3 gained |
|---|---|---|
| 2 | 1 | 18 |
| 23 | 44 | 7,304 |
| 95 | 171, 259, 347 or 435 | 255,958 to 651,430 |
| 475 | 1,383, 1,471, 1,559 or 1,647 | 2,070,734 to 2,466,206 |

(44 passes and 7,304 gaps are the period of the third regime above, 1,383 that of the fourth.) Lean proves a cycle by running it once with a *hole* in place of the unknown rest of the list, and then uses it as
many times at once as the rest allows.

- `lean/GapPass.lean` (kernel): the rules of a pass for all lists, far end included (`rec_pass`).
- `lean/FastPass.lean` (kernel): `layer`, `checkRule_valid` (a cycle checked once with a hole holds for every rest and every number of repetitions), `no_halt_of_run`.
- `lean/Starts.lean` (kernel): both starts, 2^60 steps from each, and `twin_steps` (the twin is this table started in state B).
- `lean/LongBound.lean` (compiled code, `check_long.sh`): `long_run_A` (2.1 million leaps, 32 cycles) and `long_run_twin` (2.3 million leaps, 38 cycles).
- `lean/FindRules.lean`: the search for the cycles; nothing depends on it, because Lean checks every cycle that it finds.
- `py/gapcycles.py direct`: the jumps land on 404 and 409 visits of the direct run in a row (4 million steps).

**Where it slows down.** Shortly after these bounds, near 10^2326 steps (this machine) and 10^2597 (twin), the front enters a cycle of about 60,000 leaps with 102,904 or 201,714 passes over the rest.
It comes in many versions, and each has to be found once. The older engine stopped at almost the same two places. So this wall belongs to the machine and not to the program.

The bound does not change the odds: whether a later collapse can bring a gap 1 next to a gap 0 is the same open question as before.

```sh
cd holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---
python3 py/gapcycles.py check          # 30 s
python3 py/gapcycles.py run A 60       # finds its cycles on the way
lean/check_long.sh                     # 3 minutes
lean/check_long.sh find A 7641 rules.txt
```

## What is proved, and how firmly

| level | claim | where |
|---|---|---|
| kernel | **The halting configurations.** The machine stops exactly when it reads the symbol of a halting transition (F1); the generated statement covers every configuration. | `step_none_iff`, `lean/Blank.lean` |
| kernel | **No halt in the first 10,000 steps.** The list simulator of the shared library, proved to agree with the machine's semantics, runs 10,000 steps from blank tape without a halt, evaluated by Lean's kernel. | `blank_runs_kernel`, `lean/Blank.lean` |
| native | **No halt in the first 10^7 steps.** The same run, evaluated by compiled code. | `blank_runs_native`, `lean/Blank.lean` |
| trusted | **No halt in the first 10^9 steps.** The C simulator `tools/c/triage.c` runs 10^9 steps without a halt; at the end 294,091 cells have been visited and 168,784 of them hold a 1. | `holdouts/triage.json` |
| heuristic | **Growth shape: exp/sqrt.** Left of the start, the visited part of the tape grows like the square root of the step count, the signature of a head sweeping back and forth across the whole tape and adding a cell or a few at the end of each sweep (a bouncer-like shape) (fitted exponent 0.512). Right of the start it grows like the logarithm of the step count: each new cell costs a roughly constant factor more time, the signature of a counter or of a Collatz-like map whose values are written on the tape (fitted exponent 0.028). | `tools/py/bbtools/triage.py` |
| kernel | **16 shift rules.** For every n, the head crosses n copies of a short word in a fixed number of steps per copy and leaves another word behind (for example A going left over `0111` leaves `0100`, 8 steps a copy; these are the moves that cross the 111-blocks of the counter). Generated and proved by `bbtools.symtm`, checked by Lean's kernel. | `lean/Rules.lean`, generated by `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/rules.py` |
| trusted | **The regime law, every event to 10^9 steps.** From step 223,270 on, every new cell written on the right in state D or F (16 events up to 10^9 steps) has exactly the list of segment lengths that the law P_n, Q_n, R_n predicts, with g_n = 2*3^n+5-28, y_n(j) = 3^j+2(17-n+j)-27, c_n = 161-2n. | `python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/bmap.py b1 direct 1e9` |
| trusted | **No halt in the first 2.29x10^20 steps, through the first collapse.** The macro simulator (blocks of 4 cells, crossing long runs of equal blocks in one go; exact, and it agrees with the direct simulator at 2x10^9 steps) ran 55 minutes from blank tape to step 229,416,990,524,183,704,810 without a halt. Every right-end event up to P_14 lies on the law, and P_14, at step 2,515,258,871,431,441,221, is exactly the predicted list: the oldest segment is down to 0 and the end counter is 133. The run then leaves the law, as predicted, passes the collapse without halting, and the next new cell on the right comes at step 16,989,897,072,297,977,885 with the end counter at 204; 3 such events are recorded after the collapse. | `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c MACHINE 4 1e36 - 1 r 3300`; output in `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/data/b1_far.txt`; `py/check_msim.py` |
| heuristic | **After the collapse: the next one (forecast).** The law only looks at a segment's distance from the right end, so the right end of P_13 was simulated beforehand from a shortened tape with 3, 4 or 5 kept segments. That forecast said the run would pass the collapse at P_14 without halting and that the end counter would jump from 133 to 204; the full exact run has now done exactly that (previous claim). The same shortened runs say that in the second regime the oldest segment (321 blocks) loses about 9 per cycle, so the next collapse would be some 36 generations later, near 10^46 steps. The second regime has no law yet, and nothing is known about that second collapse. | `python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/bcollapse.py b1 4` |
| trusted | **The general event law and the first collapse, reproduced (16 November 2026).** Events cycle birth, drain, drain (formulas in the section above); the collapse at P_14, run exactly on reduced tapes with 4, 5, 6 kept segments and spliced in, gives exactly the real list at step 16,989,897,072,297,977,885, and all later records of the exact run match the law continued from it. | `python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/track.py b1 200 LOG`, `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msimev.c` |
| heuristic | **The next collapse is in the middle, forecast near 4x10^34 steps** (it comes at 2.06x10^35, see above). At event 107 the segment with coefficient 2 (18th of 35) goes negative, before the oldest segment or the end counter (170 at event 105) runs out; the step count is a fit. Replaces the 10^46 forecast. | `python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/track.py b1 200 LOG` |
| heuristic | **The middle collapse in a cut-down window: no halt, not resolved.** Window runs (to 1.15x10^19 steps) do not halt but never return to the law; the left part of the tape cannot be cut off. | `python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/midwin.py 7 3 170 3000`, `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/data/b1_midwin_l7q3.txt` |
| trusted | **The whole tape as one exact counter.** Read at the left end, the tape is one ternary counter (runs of `1000`, mirrored, between walls Z, O, T); every sample of the direct run to 10^7 steps equals the model, and the counter macros equal plain sweeps on 5.07 million sweeps. | `py/cdigits.py check 1e7`, `py/tacc.py test 1e6 5e6` |
| trusted | **No halt in the first 8.2x10^51 steps, through the middle collapse.** The whole-tape run reproduces the law events, the first collapse and the msim records (`py/farcheck.py`); the middle collapse comes at 2.060x10^35 steps (two segments merge, then a third regime of the same kind). | `py/tacc.py run`, `py/farcheck.py b1` |
| kernel | **8 sweeps of the digit model, for all run lengths.** The 8 most used sweeps of the direct run to 2x10^6 steps, proved for all lengths of the long runs. | `lean/Digits.lean`, generated by `py/digits_lean.py b1` |
| kernel | **The generic counter sweep, for every number of carry digits.** A sweep whose carry passes any list of T digits and stops on a Z or an O digit, for all run lengths: T digits become Z with the same runs, the top one loses 1 or 2 blocks, the stop digit goes up by one, the end run gains 2, in 12 steps per block and 16 per carry digit plus 12 z + 20 (Z) or 12 z + 18 (O). | `sweepZ`, `sweepO`, `lean/Chain.lean`, generated by `py/chain_lean.py b1` |
| kernel | **The other stop rules, for every number of carry digits.** The odd walls b1_1, b2_2, b1_6, b1_7, b3_5, the wall pairs (b1_1 b1_2), (b1_2 b1_2), (b1_1 b3_1), (b5_3 O), and Z and O, each after no T digit, a borrow at the bottom, any T digits and a top one with `s + 1` blocks, or any T digits ending in a borrow: every chain of T digits, all run lengths. The rules that change the far end are in the next row. | `sweepGen`, `sweep_*`, `borrow_*`, `bottom_*`, `bottomT0_*`, `lean/Stops.lean`, generated by `py/stops_lean.py b1` |
| kernel | **The far-end rules, for every number of carry digits.** After the pairs (b2_3 b1_2) and (b2_3 b1_1) the sweep ends at an E0 sample, for every chain of T digits (`sweepGenE0`); from any E0 sample the next sample is E, 8 steps later, the end run becoming an O digit (`e0toE`). With the other stop rules this covers every stop part of the rule table. | `sweepGenE0`, `sweepE_*`, `sweepE0top_*`, `bottomE_*`, `e0toE`, `lean/Stops.lean`, generated by `py/stops_lean.py b1` |
| kernel | **Past b5_3, for every two chains of carry digits (4 December 2026).** b5_3 after the top T digit is crossed like a T digit (`fwdB53`) and the carry runs on into a second list of T digits and any stop; on the way back the top digit keeps its blocks and b5_3 becomes b1_7 (`retB53`). `b53Gen` turns any stop piece into this sweep; 11 sweep theorems, 14 digit rules. Every step of the collapses with large runs is now in the table. | `b53Gen`, `sweep_b5_3_*`, `lean/Stops.lean`, generated by `py/stops_lean.py b1` |
| kernel | **Sweeps on digit lists, and no halt from a closed set of digit lists.** The sweep theorems, the right end included, cut into digits, give 120 rules on lists of digits (`Sw`), each a run of the machine from sample to sample (`Sw.sound`). Blank tape reaches the sample of `D0` in 8 steps (`first_sample`). If a set of digit lists holds `D0` and every member has a rule leading back into it, the machine does not halt from blank tape (`no_halt_of_closed_D0`). Finding that set is open. | `Sw.sound`, `first_sample`, `no_halt_of_closed_D0`, `lean/Dsweep.lean`, generated by `py/dsweep_lean.py b1` |
| trusted | **The digit rules match the exact run.** 1,424,000 exact sweeps of b1 from 712 states between 2.7x10^125 and 9.6x10^235 steps: each is matched by one of the 106 rules, with the same next list and step count. From blank tape to 10^9 steps: all 151,146 sweeps, from `D0` on, are matched (33 rules occur), the right end included. | `python3 py/dsweep_check.py b1 STATES --sweeps 2000`, `python3 py/dsweep_check.py b1 --blank 1e9` |
| trusted | **No halt in the first 3.09x10^54 steps, through the middle collapse at 2.58x10^54 and the oldest-segment collapse at 2.8x10^54 to 3.0x10^54.** The lean accelerator (closed-form jumps over periods of the low system, every other sweep exact) reproduces all 206 logged states of the counter-macro run to 8.2x10^51 steps, step counts included, and its jumps equal plain sweeps wherever compared. | `py/lean.py run`, `py/lean.py verify`, `py/lean.py test`; `data/b1_lean.log` |
| trusted | **No halt in the first 6.1x10^135 steps, through the end counter merging at 4.8x10^54 and about 87 more middle collapses.** The lean accelerator with cycle reuse reproduces every logged state of the counter-macro run and of the slower lean runs, step counts included; each middle collapse takes 2 blocks from the oldest segment (241 left) and multiplies the step count by about 9. | `py/lean.py run`, `py/lean.py verify`, `data/b1_lean2.log` |
| trusted | **No halt in the first 6.5x10^197 (b1) and 7.2x10^196 (b2) steps, through the twin's oldest-segment collapse near 3.6x10^192.** The lean accelerator runs on from 3.0x10^121; in the twin the oldest segment runs out as forecast, the empty digit is absorbed and the usual cycle returns by 1.2x10^194. | `py/lean.py run`, `data/b1_lean4.log`, `data/b2_lean4.log` |
| trusted | **No halt in the first 3.07x10^228 (b1) and 2.0x10^229 (b2) steps, through b1's second-segment collapse near 1.85x10^228.** The empty digit passes under the top digits and is absorbed at 3.07x10^228, one segment fewer; the twin runs on in its usual cycle. | `py/lean.py run`, `data/b1_lean5.log`, `data/b2_lean5.log` |
| trusted | **No halt in the first 1.18x10^261 (b1) and 8.5x10^260 (b2) steps.** The lean accelerator runs on from 9.6x10^235 as jobs of the long-run tool; learns of long periods are saved part way and resumed, with the same result as an uninterrupted learn. | `py/lean.py run`, `data/b1_lean6.log`, `data/b2_lean6.log` |
| heuristic | **The next collapses do not halt (tried ahead of time).** On today's tape with the digit that runs out first set to 0 (b2: the oldest segment, due near 10^192; b1: the second segment, due near 10^228), the exact run passes the collapse without a halt and returns to known patterns. The real tape will have more bottom digits by then. | `py/probe.py`, `data/probes/` |
| trusted | **The sweep rules form a short table.** Every exact rule of a run over one cycle (about 295) is a stop rule plus a carry chain that does not depend on its length: the generic Z and O stops, 3 borrows that start odd walls, the odd-wall cascades that merge back, and the end rule. | `py/ruletable.py table`, `data/rule_table_b1.txt` |
| trusted | **The margin of a collapse is a conserved pair quantity (4 December 2026).** Under the cycle law D_j = a_(j-1) - a_j/3 (and E = a_0 - 2a_1/9 for the oldest pair) never changes; digit j runs out before its far neighbour exactly when D_j > 0, leaving D_j blocks beside the collapse. Untouched pairs have D = -(3^m + 18) exactly; the only positive ones are about 10^27. Whether a sum of D's can ever come within 5 is open and looks Collatz-like. | `python3 py/cascade.py pairs b1 data/b1_lean_last.txt` |
| open | **Does it halt from blank tape?.** Not known. Halting needs the head in state D on a 0 with `1 1` to its right (D0 → 1RE, E1 → 1RF, F1 halts). The law never produces it, and neither did the first collapse, the middle collapses at 2.06x10^35 and 2.58x10^54, or the oldest-segment collapse at 2.8x10^54 to 3.0x10^54 (exact runs). The next oldest segment holds 293 blocks; the run goes on from 3.09x10^54 steps. |  |

## Lean

`lean/Rules.lean` is generated by `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/rules.py` (one script for all eight machines of this worker;
`--check` compares the files instead of writing them) and is listed in `lean/check.sh` after `Blank.lean`:

`lean/Digits.lean` (8 sweeps of the digit model) is generated by `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/digits_lean.py b1` (`b2` writes the twin's file) and
listed after `Rules.lean`. `lean/Chain.lean` (the generic sweep for every carry length) is generated by
`holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/chain_lean.py b1` (`b2` for the twin), and `lean/Stops.lean` (the other stop rules) by
`holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/stops_lean.py b1`, and `lean/Dsweep.lean` (the sweeps on digit lists) by
`holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/dsweep_lean.py b1`; they are listed last:

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/lean/check.sh
python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/rules.py --check
python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/digits_lean.py b1 --check
python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/chain_lean.py b1 --check
python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/stops_lean.py b1 --check
python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/dsweep_lean.py b1 --check
```

## Pages

- [`pages/holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/explainer.html`](../../pages/holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/explainer.html)
- [`pages/holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/proof-status.html`](../../pages/holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---`](../1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---/README.md): rename A→C, B→A, C→B, D→D, E→E, F→F; it is this table started in state B

<!-- end of related machines -->
