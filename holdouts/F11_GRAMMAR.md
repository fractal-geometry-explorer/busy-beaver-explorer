# F11 read through grammar compression (brainstorm-50 item 28)

23 December 2026. Machines: the 29 F11 machines on route `decode` that have no model yet (the same 29 as the defect
count of item 29). Everything here is read off runs: it is observation, not proof.

## The method

Tools: `tools/grammar/` (README there). For each machine:

1. **Turn sequence.** `turnseq` runs the machine and writes one token per turn of the head: the new direction, the
   state, and a jump. For a turn at a new end of the tape the jump is how far that end moved; for a turn inside the
   tape it is the turning cell minus the turning cell of the previous turn in the same direction. A head that zigzags
   through a periodic background writes a periodic token sequence, whatever the absolute position.
2. **Grammar modulo exponents.** `repair2` is Re-Pair (replace the most frequent pair of adjacent symbols by a new
   symbol, repeat) with two additions. A run `Y Y … Y` of m copies becomes one symbol `Y*` that carries m as a
   *parameter*, and a long jump (more than 32 cells) becomes its token class with the jump as a parameter. Pairs are
   counted on the parameter-free skeleton, and the parameters ride along: a loop symbol whose copies carry parameters
   keeps the table of them, one row per copy. The grammar is lossless (`levels.py --verify` regenerates the tokens).
3. **Hierarchy.** `levels.py` prints the top-level word as nested loops and classifies every column of every
   parameter table: constant, affine in the copy index, quadratic, constant with a few exceptions, or irregular.

Runs: 10^9 steps or 10^8 turns, whichever came first (13 minutes for the 29 on 4 cores).

## What the columns mean

- **skeleton**: length of the top-level word plus two per rule, parameters not counted.
- **exponent**: growth exponent of the skeleton between the first sixteenth of the turn sequence and all of it. Near 0:
  the same words keep serving and only the counts change. Near 1: new words keep appearing as fast as the run goes.
- **parameters left**: numbers that remain after the laws (a constant column costs 1, an affine one 2, an irregular
  one a number per copy).
- **in loops**: share of the turns inside a loop, and inside a loop within a loop.
- **counter phases**: share of the turns inside a loop of at least 8 copies in which some parameter is affine in the
  copy index with nonzero slope, and the number of such loops. This is a stretch where the machine provably repeats
  one round with registers moving by fixed amounts.

## Result: three classes

| class | machine | steps | turns | skeleton | exponent | parameters left | depth | in loops, depth ≥1 / ≥2 | counter phases |
|---|---|---|---|---|---|---|---|---|---|
| A | `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` | 5.0e+08 | 1.0e+08 | 1,772 | 0.08 | 65,864 | 5 | 100% / 97% | 93% (26) |
| A | `1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF` | 3.3e+08 | 1.0e+08 | 4,196 | 0.18 | 46,201 | 3 | 100% / 95% | 90% (28) |
| A | `1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---` | 3.3e+08 | 1.0e+08 | 5,831 | 0.22 | 52,835 | 4 | 100% / 92% | 84% (27) |
| A | `1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---` | 3.3e+08 | 1.0e+08 | 4,687 | 0.20 | 51,266 | 4 | 100% / 94% | 82% (21) |
| A | `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | 1.0e+09 | 2.1e+06 | 5,035 | 0.28 | 503,336 | 2 | 71% / 4% | 69% (14) |
| A | `1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---` | 3.0e+08 | 1.0e+08 | 38,784 | 0.33 | 263,193 | 4 | 98% / 71% | 50% (78) |
| B | `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB` | 1.0e+09 | 1.3e+06 | 17,465 | 0.33 | 582,561 | 6 | 29% / 14% | 0% (4) |
| B | `1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD` | 4.0e+08 | 1.0e+08 | 5,085 | 0.17 | 112,052 | 3 | 100% / 37% | 0% (0) |
| B | `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` | 1.0e+09 | 6.7e+06 | 9,168 | 0.40 | 353,640 | 4 | 81% / 31% | 0% (0) |
| B | `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` | 3.0e+08 | 1.0e+08 | 25,241 | 0.40 | 102,374 | 2 | 100% / 0% | 0% (0) |
| B | `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | 2.9e+08 | 1.0e+08 | 59,911 | 0.41 | 906,396 | 4 | 97% / 23% | 0% (0) |
| B | `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` | 7.4e+08 | 1.0e+08 | 32,120 | 0.42 | 2,303,476 | 4 | 95% / 70% | 0% (0) |
| B | `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA` | 6.0e+08 | 1.0e+08 | 66,912 | 0.52 | 1,382,618 | 4 | 98% / 42% | 0% (0) |
| B | `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | 3.7e+08 | 1.0e+08 | 272,709 | 0.52 | 537,794 | 3 | 90% / 1% | 0% (0) |
| C | `1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB` | 2.8e+08 | 1.0e+08 | 451,740 | 0.87 | 3,365,317 | 4 | 81% / 36% | 0% (42) |
| C | `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` | 2.3e+08 | 1.0e+08 | 110,711 | 0.64 | 780,778 | 4 | 96% / 50% | 0% (0) |
| C | `1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC` | 3.0e+08 | 1.0e+08 | 364,473 | 0.69 | 1,439,921 | 3 | 89% / 52% | 0% (0) |
| C | `1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---` | 2.8e+08 | 1.0e+08 | 162,598 | 0.69 | 1,934,542 | 3 | 80% / 37% | 0% (0) |
| C | `1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA` | 3.0e+08 | 1.0e+08 | 498,939 | 0.69 | 1,987,235 | 3 | 84% / 46% | 0% (0) |
| C | `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---` | 2.8e+08 | 1.0e+08 | 159,482 | 0.71 | 1,974,195 | 4 | 80% / 37% | 0% (0) |
| C | `1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC` | 2.5e+08 | 1.0e+08 | 626,376 | 0.79 | 3,301,678 | 3 | 74% / 26% | 0% (0) |
| C | `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---` | 5.7e+08 | 1.0e+08 | 297,145 | 0.79 | 5,536,586 | 3 | 50% / 6% | 0% (0) |
| C | `1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD` | 3.0e+08 | 1.0e+08 | 758,853 | 0.81 | 3,202,641 | 3 | 75% / 33% | 0% (0) |
| C | `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` | 2.7e+08 | 1.0e+08 | 615,942 | 0.86 | 1,503,369 | 3 | 61% / 1% | 0% (0) |
| C | `1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---` | 1.0e+09 | 5.9e+07 | 1,027,996 | 0.86 | 2,328,947 | 2 | 12% / 0% | 0% (0) |
| C | `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` | 6.1e+08 | 1.0e+08 | 2,894,978 | 0.86 | 4,691,412 | 3 | 19% / 0% | 0% (0) |
| C | `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB` | 2.0e+08 | 1.0e+08 | 400,521 | 0.86 | 1,870,662 | 3 | 76% / 1% | 0% (0) |
| C | `1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC` | 4.3e+08 | 1.0e+08 | 2,965,021 | 0.91 | 4,249,016 | 3 | 57% / 2% | 0% (0) |
| C | `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` | 2.7e+08 | 1.0e+08 | 616,016 | 1.21 | 4,996,346 | 5 | 79% / 22% | 0% (0) |

**A. Counter programs (6 machines).** Half or more of the run is a handful of long loops whose parameters move by
fixed steps: the machine is a register machine, and each loop is one instruction running until a register runs out.

- `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB`: 93% of 10^8 turns in 26 loops; the whole skeleton is 1,772 symbols.
  The registers are exponents of the 4-cell zigzag `(>E-4 <F-4)` and the long jumps beside them, and the slopes are
  powers of two that differ from loop to loop: −1 and −4 in one kind of loop, −2, −8, +1 and +2 in another, −4 and
  −16 in a third. Largest loop: 169 copies, 25% of the run, 50 affine parameters and 19 constant ones.
- The T27 table, `1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---`, `1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---` and
  `1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF`: 82 to 90% in 21 to 28 loops; the largest loops all have slopes ±1 in pairs (one
  domain loses a word per round, another gains one). This is the round law found by hand on 14 December (`F11_SEAS.md`,
  group C), now found by the grammar without being told where a round starts. The longest loop of the first machine
  has 1,149 copies and holds 36% of the run.
- `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD`: 69% in 14 loops, the largest 2,426 copies. Each copy has two parameters
  with slope −8 and 54 jumps that are irregular but drawn from a small set (602, 606, 620, 624, 626, 630, …): the
  control word at the left end read as digits.
- `1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---`: 50% in 78 shorter loops (the largest have 117 to 333 copies), slopes (−4, −2, −2, +2) in the largest.

For these six the next step is mechanical: list the loop bodies (the instruction set) and the rewrites between loops.
`levels.py --show` already prints each loop with its registers and slopes.

**B. Small skeleton, no affine loop (8 machines).** The skeleton stays small (exponent 0.17 to 0.52), so the run is
built from a fixed stock of words, but no long loop with moving counters was found. Two different reasons show in
the read-outs:

- Rounds are alike but not identical. In `1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD` and
  `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` consecutive sweeps cross the same domains with counts moving by one
  (898, 899; 1584 to 1589; 3373, 3374; 77, 76), but a wall is rewritten on every sweep, so two rounds never have the
  same skeleton and the grammar does not fold them. These two are counter machines in all but the folding and are
  the best candidates to move to class A with a tolerance for a changing wall.
- A dilute gas. The three `01`-sea machines (`1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE`,
  `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA`, `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB`) cross the sea without
  turning, so the turn sequence only sees collisions: few tokens, long irregular jumps, and no loop. Turn sequences
  are the wrong lens for them; the defect census of item 29 is the right one.

**C. The skeleton grows with the run (15 machines).** Exponent 0.64 to 1.2: new words appear nearly as fast as turns.
In most of them the turns are still inside short constant loops (zigzags), but there is no level above that. These
are mostly the irregular-zone machines of groups B, E and F of `F11_SEAS.md`, and the grammar agrees with the sea
census that they have no short description at this level. Nothing here suggests a counter reading for any of them.

## Limits

- The loop finder needs exact repetition of the skeleton. A machine whose rounds differ by one wall is missed (class
  B, first kind).
- Parameter laws are fitted per loop. A law that links one loop to the next (the instruction changes) is not fitted.
- The run lengths are short (2·10^8 to 10^9 steps). A machine can change class later.
- The full read-outs (four largest top-level elements per machine) are in the project files,
  `notes/f11-grammar/readouts/`; the numbers are in `f11_grammar.json`.
