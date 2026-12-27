# F01: every sweep is a small transducer

Item 21 of the 21 December 2026 brainstorm ("F01, periodic blocks driven by a bounded engine: infer the transducer of
a pass from tape snapshots"). Thread "Learn F01's bounded-engine transducers", 21 December 2026. Tool and method:
`tools/sweep-transducer/README.md`. One report per machine: `holdouts/<machine>/TRANSDUCERS.md`.

## Result

For all 15 F01 machines on route `decode`, **everything the head does between two turns is a run of a one-way
transducer with 4 to 24 states**. The states are crossing sequences (the states in which the head crosses one cell
boundary during one sweep, at most 9 crossings), learned from the first 3·10^7 steps, and **every one of the 23 to
58 transitions per machine passes an exact check against the machine table**, so each transducer is a correct
description of a sweep on every tape it accepts. On a run ten times as long (3·10^8 steps) 13 of the 15 machines need
no new crossing sequence; `1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB` gains 1 and
`1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB` gains 4.

So the family's name is accurate in a precise sense: the long stretches of tape are rewritten by a finite-state
device, and all the unbounded behaviour sits where the head turns. Most turns are *inside* the tape (a counter, a
level boundary or a wall), not at its ends; the turn rules are the part still to be decoded.

This does not decide any machine. It gives three things a proof can use:

1. **The block rewrites of every sweep**, as cycles of the transducer (tables below and in each report). Where earlier
   decodes named the words, the cycles find the same words automatically (for example `v = 10100100` and
   `u = 11111010` of `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---`).
2. **Sweep shapes**: each sweep compressed to runs of cycles with exponents, `(u>v)^n [glue] (u'>v')^m ...`. For the
   level and counter machines a handful of shapes cover nearly all sweeps; for the soup machines (T37 trio,
   spaghetti) thousands of shapes occur. A shape-to-shape map with the exponents as counters is the natural next
   step (a counter machine read off the transducer).
3. **Halting windows**: in 14 of the 15 machines a halt inside a sweep needs one particular transducer state to meet
   the symbol it has never met, right after one particular word. That is a concrete invariant to prove ("in this
   phase, word w is always followed by b"). In `1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB` no learned state is one
   symbol away from the halt: a halt needs a crossing sequence never seen.

## The 15 machines

States: rightward / leftward sweep transducer. Turns inside: how many right turns, and how many left turns, happen more than one cell from the end of the
visited tape, out of all turns in 3·10^7 steps. Main rewrite: the busiest cycle of each direction,
tape order, before > after, with its share of the sweep's cell visits.

| machine | states | checked | 10x run | turns inside (R / L) | main rightward rewrite | main leftward rewrite | halting window |
|---|---|---|---|---|---|---|---|
| `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` | 11 / 20 | 39/39 | closed | 220 of 2,409 / 2,398 of 2,408 | `01>11` and `0100>0101` | `11101011>01001001` (99%) | rightward A meets 1 after `00100101` |
| `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` | 10 / 20 | 38/38 | closed | 220 of 2,409 / 2,398 of 2,408 | `01>11` and `0010>1010` | `01111101>00101001` (99%) | rightward F meets 1 after `00101001` |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` | 20 / 10 | 39/39 | closed | 2,285 of 2,295 / 72 of 2,295 | `10101111>00100101` (99%) | `10>11` and `0100>0101` | leftward F meets 1 before `10010100` |
| `1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---` | 20 / 8 | 35/35 | closed | 0 of 2,378 / 2,368 of 2,378 | `01>01` (99.6%) | `01>10` (100%) | rightward F meets 1 on the first cell after a left turn |
| `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA` | 13 / 4 | 23/23 | closed | 7,701 of 7,798 / 3,758 of 7,797 | `0101>1111` (97%) | `11>10` (98%) | rightward E meets 1 on the first cell after a left turn |
| `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA` | 14 / 11 | 36/36 | closed | 16 of 3,956 / 3,931 of 3,955 | `011>111` (99%) | `111>101` (99%) | rightward E meets 1 after `11011011` |
| `1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB` | 15 / 14 | 40/40 | +1 state | 3,589 of 4,318 / 1,685 of 4,317 | `100>001`, `1>1` | `0101>1100`, `010>010` | none one symbol away |
| `1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE` | 14 / 16 | 42/42 | closed | 1,329 of 4,250 / 3,651 of 4,250 | `1010>0011`, `010>010` | `010>001`, `1>1` | leftward state FEB meets 0, only at a turn |
| `1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA` | 14 / 8 | 32/32 | closed | 11,710 of 12,682 / 11,373 of 12,681 | `001>101`, `11011>01101` | `01011>01010` (65%), `1011>1110` | leftward F meets 0 before `01101011` |
| `1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE` | 14 / 8 | 32/32 | closed | 9,536 of 10,511 / 9,234 of 10,510 | `100>110`, `11011>01101` | `10101>00101` (64%), `1101>0111` | leftward C meets 0 before `01101011` |
| `1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE` | 14 / 8 | 32/32 | closed | 9,502 of 10,476 / 9,197 of 10,476 | `010>011`, `10111>11010` | `10101>00101` (64%), `1101>0111` | leftward D meets 0 before `01101011` |
| `1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA` | 24 / 16 | 53/53 | closed | 12,053 of 12,254 / 8,781 of 12,253 | `111>110`, `110110111>101110101` | `1101>0111` (66%), `10>11`, `01>11` | leftward E meets 0 before `01101101` or `01110101` |
| `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB` | 24 / 20 | 58/58 | closed | 10,817 of 11,112 / 7,862 of 11,112 | `111>101`, `110111110>110101101` | `1101>0111` (66%), `10>11`, `01>11` | leftward E meets 0 before `01101101` or `01110101` |
| `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` | 19 / 18 | 50/50 | closed | 99,199 of 100,293 / 98,862 of 100,292 | `101>010`, `010>110`, `1>0` | `01>10`, `01010>01101`, `010>011` | rightward E meets 0 after `01011010` |
| `1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB` | 14 / 19 | 45/45 | +4 states | 71,310 of 72,831 / 70,673 of 72,830 | `10>01` (69%), `111>010` | `01010100101>11101010101` (67%), `0001>1101` | leftward C meets 1 before `10101010` |

## Readings

- **Twin pair** `1RB---_0RC1RA_...` / `1RB0LD_0RC1RA_1RD1RF_...` (same run, `lean/Twin.lean`): identical counts of
  sweeps and cell visits, as expected. Leftward sweeps turn the 8-cell word `11101011` into `01001001`; rightward
  sweeps undo it in two 4-cell halves. Right turns are at the tape end; left turns are at the counter, about 1,100
  cells in. `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` has the mirror picture (8-cell word rewritten by the
  rightward sweep, undone in halves by the leftward one; turns at the other ends).
- **Level stack** `1RB0LD_0RC1RA_1RD1RE_...`: the sweeps only ever see `(01)^m`; a leftward sweep shifts its phase
  (`01>10`) and a rightward one restores it, so all the work is at the left turn, the boundary of level 1.
- **Word over 1 and 10** `1RB0RF_1LC0RC_...`: the smallest transducers (13 and 4 states). A rightward sweep turns
  `0101` into `1111` and a leftward sweep turns `11` back into `10`.
- **110-units** `1RB1LD_0RC1RC_...`: rightward `011>111`, leftward `111>101`, both 99%; right turns at the end,
  left turns inside.
- **Level machines** `1RB0RE_0LC0RF_...` and its same-table partner `1RB1RA_1LC0RB_...` (mirrored): the sweep
  shapes are the known phases, for instance rightward `(11100>01101)^n [1>0] (1>1)^n (001>010)^n`, which is the
  block `00111`, a few ones and the pile of `100` words. The longer run adds one crossing sequence for the first one.
- **T37 trio** (`1RB0LD_0RC1RA_1RD1RB_...`, `1RB1LB_1LC0LD_...`, `1RB1RF_1RC1LC_...`, one table): transducers of
  exactly the same size (14 and 8 states, 32 transitions) and the same rewrite words up to phase; thousands of sweep
  shapes, the "soup" of period-5 words.
- **T122 pair** (`1RB1LD_0LC1RC_...`, `1RB1RD_1RC1LD_...`): 24 states rightward; besides `111>110`/`111>101`, a 9-cell
  cycle carries most rightward traffic, and leftward sweeps are two thirds `1101>0111`.
- **Spaghetti** `1RB0RC_1LC0RB_...` and **period-11** `1RB1LC_1LA0RE_...`: almost every turn is inside the tape
  (sweeps are short), and there are thousands of sweep shapes; the transducers are still small.

## Turn rules (added later on 21 December)

Where does a sweep stop? For every cell a sweep reaches, take the state in which the head first enters it and the
symbols (before the sweep) of the k cells on each side. Call that key a *wall* if the sweep turns there. The turn
rule is **local at k** if no key ever both turns and passes. Over 3·10^7 steps:

- **27 of the 30 turn directions are local**, at k = 2 to 24, and 13 of them need at most 20 walls. The cleanest:
  - `1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---`: every rightward sweep turns at the blank end (1 wall). All but 18
    leftward sweeps turn in state E on the `0` between a run of 1s and the `(01)^m` zone, `1111111[0]11010101`:
    the boundary of level 1.
  - `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA`: leftward sweeps have 3 walls at k = 4. 7,042 of the 7,423
    rightward sweeps turn in state C on `01010101[1]1111111`, where the `(01)` zone meets the block of ones.
  - `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA`: rightward sweeps have 2 walls, both at the blank end.
  - `1RB0RC_1LC0RB_...` (spaghetti): its 55,000 rightward turns, nearly all inside the tape, fall under 6 walls at k = 4.
- **3 directions are not local** within 24 cells on each side:
  - The rightward turns of the T122 pair (`1RB1LD_0LC1RC_...`, `1RB1RD_1RC1LD_...`) happen inside long runs of 1s
    (`11011111[1]1111111`), at a place no window of 24 cells fixes. A count decides where the sweep stops: this is
    the counter.
  - In `1RB0LD_0RC1RA_1RD1RE_...`, 2 of 2,364 leftward turns are in conflict (rare events at the deeper levels).
- With a large k and hundreds of walls (k = 16 to 24 with 84 to 471 walls), "local" may partly be memorization of
  the window. The k = 4 and k = 8 rules with a handful of walls are the meaningful ones.

So for most of these machines, the run is two checked transducers plus a short list of walls. The counting lives in
how far apart the walls are, that is, in the exponents of the sweep shapes. Each report's "Turn rules (walls)"
section has the conflict counts for k = 2, 4, 8, 16, 24 and the busiest walls (`tools/sweep-transducer/walls.py`).

| machine | rightward: local at | walls | leftward: local at | walls |
|---|---|---|---|---|
| `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` | k = 16 | 16 | k = 4 | 4 |
| `1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA` | k = 8 | 43 | k = 16 | 87 |
| `1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---` | k = 4 | 1 | **no** (2 of 2,364 in conflict) | 11 |
| `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` | k = 16 | 16 | k = 4 | 4 |
| `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` | k = 4 | 6 | k = 8 | 16 |
| `1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB` | k = 16 | 185 | k = 8 | 12 |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` | k = 4 | 4 | k = 16 | 20 |
| `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA` | k = 8 | 51 | k = 4 | 3 |
| `1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE` | k = 8 | 43 | k = 16 | 84 |
| `1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB` | k = 8 | 22 | k = 24 | 471 |
| `1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA` | **no** (309 of 7,656 in conflict) | 20 | k = 16 | 62 |
| `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA` | k = 2 | 2 | k = 24 | 87 |
| `1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE` | k = 8 | 10 | k = 16 | 194 |
| `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB` | **no** (560 of 7,014 in conflict) | 23 | k = 16 | 88 |
| `1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE` | k = 8 | 43 | k = 16 | 84 |

## Counter models (four machines with the fewest walls)

`tools/sweep-transducer/shapes.py` takes the whole tape at every turn on the side with the fewest walls and writes it
as blocks with counts (its *shape*). For each pair of consecutive shapes, it fits each count of the second by the
simplest exact rule over all instances: a constant, `a+c`, `r·a+c` or `a+b+c`. The rules are fitted on 3·10^7 steps,
then checked on the turns of a run to 10^8 steps that come after the fitted part. Each machine's report has a
"Counter model" section with the shapes and rules.

| machine | turns (3·10^7) | shapes | later steps predicted exactly | wrong | shape pair never seen |
|---|---|---|---|---|---|
| `1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---` | 2,378 | 6 | **1,536** | 0 | 0 |
| `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA` | 7,797 | 457 | 1,032 | 0 | 3,836 |
| `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA` | 3,956 | 104 | 96 | 2,279 | 1,023 |
| `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` | 2,408 | 2,408 | 0 | 0 | 2,843 |

- **`1RB0LD_0RC1RA_1RD1RE_...` closes over the whole check, with 6 shapes.** The main step is `(1)^a (01)^b 0 <A> ...`
  → `a-3, b+5`: each round trip turns three 1s into five copies of `01`, the rule already in this machine's README.
  When a runs down, the exits go by the remainder of a mod 3 to rebuilt levels, and the second level appears as
  `(1)^n (01)^n (1)^n (01)^n`, with the same step `c-3, d+5` on level 1. The rules for the rare exits are fitted on 2
  to 4 instances each, so they are fits, not laws. The README's stack map is the proved form. Deeper levels will need
  new shapes later in the run.
- **`1RB0RF_1LC0RC_...`: within an era only the left end moves.** The busy steps are a two-turn cycle that changes
  the first few counts (`b-2, c-1`, then `c+4, d-1`). Every other count of the word, dozens of blocks, is copied
  unchanged. No rule fails. Each new era brings a new shape (3,836 unseen pairs), because the shape records the inert
  word as constants. The next model should treat that word as a parameter that an era transition rewrites, which is
  the "rest of the word" the README calls undecoded.
- **`1RB1LD_0RC1RC_...`: the counts in the defect zone are not simple functions of the previous counts.** 2,279 wrong
  predictions show that the zone near the left turn needs more than one-step affine rules, matching the README's
  "the zone's rule is not decoded".
- **Twin pair: every snapshot is its own shape.** The four-valued digits between the `01011111` runs make different
  glue at each turn, so this block compressor finds no repeated shape. The README's digit-counter model is the right
  level of description, and the compressor would need the digits as an alphabet.

## Next steps

- Counter models: for `1RB0RF_1LC0RC_...`, treat the inert word as a parameter and learn the era transition on it;
  for the twin pair, compress with the four-valued digits as letters; for `1RB1LD_0RC1RC_...`, model the defect
  zone with rules over several turns.
- For the T122 pair, find the count that decides the rightward turn inside the runs of 1s.
- Prove the halting windows as invariants of the sweep shapes ("word w is always followed by b in this phase").

## In Lean (23 December)

The last step above is done. `tools/lean/TM/Tiling.lean` proves, for any machine, that cell tiles which agree on
their shared boundaries are the machine's run on the whole word (`Tile.append`, `Tile.appendR`), in every tape
around the word. A *tile* of a block of cells says how the head crosses its two boundaries (the two crossing
sequences) and what the block holds afterwards; it is defined from runs of the machine, and one cell's tile is
decided by running the table on it (`check`, `check_sound`).

`tools/sweep-transducer/leangen.py` writes `lean/Transducers.lean` in each of the 15 folders from a run of 3·10^8
steps (so the 5 crossing sequences that only the longer run meets are included):

- `sweepR_ok`, `sweepL_ok`: every learned transition is the table's action on its cell, by `decide`;
- `sweepR_run`, `sweepL_run`: every path of a transducer is the machine's sweep over the word it reads;
- `rewriteR_i`, `rewriteL_i`: a cycle through a state with a single crossing, as an ordinary run
  `L p> u^k R → L v^k p> R` for every k; `cycleR_i`, `cycleL_i`: the other cycles, as tiles. The words of a cycle
  may be a rotation of the ones in the tables above, because the theorem starts the cycle at a single-crossing state.

- `turnR_ok`, `turnL_ok`: the *turn tiles*, checked the same way. A turn tile is the turning cell with the crossings
  of the arriving sweep followed by those of the leaving sweep on one side, and no crossing on the other.
- `excursionR_run`, `excursionL_run`: a sweep, a turn tile and the sweep back are one run of the machine: the head
  goes out over a word, turns and comes back, never passing the turning cell (`TM.Tiling.excursionR`, from
  `Tile.seq`: tiles compose in time).

All 15 files compile with the axioms `propext` and `Quot.sound` only.

### Turns need very few tiles

The walls above describe a turn by the tape around it (up to 471 windows). As tiles, turns are much simpler: the
crossing sequence the sweep arrives with already says that it will turn. Over 3·10^8 steps, 1 to 3 turn tiles per
direction cover every turn between two sweeps of at least 30 cells:

| machine | tiles, arriving rightwards | turns covered | tiles, arriving leftwards | turns covered |
|---|---|---|---|---|
| `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` | 3 | 8,293 | 2 | 8,305 |
| `1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA` | 3 | 67,989 | 1 | 71,146 |
| `1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---` | 1 | 7,430 | 2 | 7,429 |
| `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` | 3 | 8,293 | 2 | 8,305 |
| `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` | 2 | 201,097 | 2 | 205,382 |
| `1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB` | 2 | 7,557 | 1 | 7,958 |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` | 2 | 6,956 | 3 | 6,947 |
| `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA` | 2 | 20,384 | 1 | 20,369 |
| `1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE` | 3 | 37,420 | 1 | 39,804 |
| `1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB` | 3 | 7,317 | 3 | 8,033 |
| `1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA` | 2 | 15,868 | 2 | 11,462 |
| `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA` | 1 | 12,696 | 1 | 12,723 |
| `1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE` | 1 | 7,232 | 2 | 6,850 |
| `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB` | 2 | 14,834 | 2 | 11,013 |
| `1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE` | 3 | 37,362 | 1 | 39,744 |

So each machine's run, as far as it was followed, is a chain of entries from three small checked tables (two
transducers and the turn tiles), glued by equal crossing sequences. Which entry applies where is not local: a
sweep's crossing sequences are fixed only by the whole sweep and its turn.

### What stays an observation

Closure: that the run from blank tape only ever makes sweeps and turns of these tables. No entry contains the
halting instruction, so closure would prove the machine never halts; it is as hard as the machine. The tables turn
the question into one about words: is the set of tapes reachable by chained excursions closed? The short sweeps
(under 30 cells, mostly at the start of the run) are not in the tables either.

## Closure attempt: windows at turns (23 December, negative)

Is there a regular set of tapes that the excursions preserve and that excludes the halt? Two facts first.

- **It is the same question as a closed regular language over cells.** One excursion (sweep, turn, sweep back) is a
  rational relation on tapes, so a regular invariant at turns gives a regular invariant at every step and back.
  `TECHNIQUES.md` part 5 records that CTL, n-gram CPS, FAR (one learner there uses crossing sequences), ARMC and WFAR
  closed none of these machines. The sweep view can only make such an invariant smaller, not make one exist.
- **Screen** (`tools/sweep-transducer/kgrams.cpp`, 10^10 steps each): the set of 12-cell windows of the tape at the
  instants a turn is detected, tagged by the side of the head, stops growing early for three machines and stays
  fixed from 4·10^7 to 10^10 steps: the twin pair `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` /
  `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` (717 windows) and `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD`
  (1,174 windows, over 66 million turns). The other twelve keep meeting new windows.

For the twin pair, `tools/sweep-transducer/closure.py` then checks the natural invariant "every window left of the
head is one of the seen left windows, every window right of it one of the seen right windows" by exploring all
sweeps from all such tapes (cells ahead of the sweep are any cells the windows allow). **It is not closed, at window
length 12, 16, 20 or 24**, and letting the window sets grow until closed did not finish in 15 minutes at length 12. The tape that breaks it shows
why: a leftward sweep turns a run of 1s into copies of `001`, three cells at a time, and what is left at the end of
the run depends on its length mod 3. A set of windows cannot hold a count mod 3 over a long run, so it admits runs
of the wrong length, and their sweeps leave words the machine never writes. The window sets themselves are right
(`turn_windows.py` recomputes them from full tapes).

So the stable windows are real but are not an invariant by themselves. A closed language here has to carry the run
lengths mod 3 at least, and for the twin pair the digit counter as well; that is the README's counter model, not a
window language. The same check fails for `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` at
window length 12 (first unseen window `000101010011`, ahead of a leftward sweep). Not tried: windows over run-length
tokens with residues (`tools/far/tokfar.cpp` did that at cell level without success).
