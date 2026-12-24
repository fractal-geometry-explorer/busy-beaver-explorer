# 1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 154944, a six-state holdout of group G05 ("Chaotic Fractal Type 1" on the community tracker).
**Open.** The tape is a row of *units* `(10)^x 00 (10)^y 110 0 1^w 0`. A unit that has blank cells to its left runs
a *phase*: each cycle moves one pair out of y, puts three pairs into x and two 1s into w, and uses six of the blank
cells. When y is 0 the unit *turns*: its x becomes a wall of 1s and its w-block becomes the blank cells of the unit
to its right, which now runs its own phase, and so on down the tape; when the blank cells run out the head comes
back and the wall becomes a new unit whose y is the old x. Lean proves the cycle and the phase at any depth, the
turn and the return, for all sizes. What happens where two units meet is now a table of 134 rules, one per kind of
left turn of the head, each proved in Lean for all sizes and any tape around it; every one of the 35.6 million left
turns of the run up to 5.1·10^36 steps is an instance of one of them (or starts a proved phase jump). The table is
not known to be complete: its last rule was first needed at 8·10^32 steps. The run-length simulator `c/macro.c`
(exact, tested against the plain simulator) runs 5.1·10^36 steps without a halt.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RA |
| B | 1LC | 1RA |
| C | 0LD | 1LD |
| D | 0LE | 0LC |
| E | 1LA | 0LF |
| F | --- | 1LC |


## Decided upstream (17 December 2026): never halts

[busycoq pull request 158](https://github.com/ccz181078/busycoq/pull/158) (ddwalias; merged on 18 December 2026 and consolidated by the maintainer into BB6 8263e43 as `verify/FT7Pair.v`, theorem `TM21.nonhalt`; rebuilt here: Coq 8.20.1, 50 s, closed under the global context, coqchk OK) proves `nonhalt : ~ halts tm c0` in `verify/M_1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_HHH1LC.v` (85 lines).
Compiled here on 17 December 2026 (Coq 8.20.1, BB6 1db1e73, 7 s, closed under the global context; coqchk OK, 97 s). Its proof is short: mirrored and with its states renamed, this machine is `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` started in state E instead of A, so it reuses that proof's symbolic runner, block laws and stack invariant and only adds the opening run from the E start.

## What it does

**The unit and its phase.** Write `U x y w = (10)^x 00 (10)^y 110 0 1^w 0` and

    P x y w R  =  0^inf A>0 U x y w R

(head in state A on the cell left of the unit, blank to the left). Two returns of the head make one cycle:

    0^6 A>0 U x (y+1) w   ->   A>0 U (x+3) y (w+2)        in 8x + 4y + 30 steps

for every x, y, w and whatever is left of the six 0s and right of the unit. The unit grows by six cells to the
left. So k cycles need 6k blank cells: `0^(6k) A>0 U x (y+k) w -> A>0 U (x+3k) y (w+2k)` in
k(8x+4y+16) + 14k² steps.

**The same against a wall of 1s.** With 1s to its left instead of 0s (the head on the last 1) the unit runs a
slower cycle that takes two 1s from the wall:

    1 1 <A U (x+1) (y+1) w   ->   <A U (x+2) y (w+2)       in 8x + 4y + 30 steps

**The turn.** When y is 0 the unit cannot cycle. With nine blank cells to its left,

    0^9 A>0 U x 0 w   ->   1^(2x+10) <A  1 0 1^(w+4) 0      in 14x + 60 steps

(`<A`: the head on the last 1 of the wall). The head then erases `1 0 1^(w+4)` on its way right, and the unit to
the right finds itself with about w blank cells to its left: it runs its own phase with them. The whole machine is
this, nested: each unit that turned is a wall, its w-block the blank cells (the *gap*) of the next unit.

**The return.** When the gap is used up the head goes back left and the wall comes back as pairs:

    0^4 A>0 (10)^(x+1) 11 000   ->   A>0 U 1 x 2             in 4x + 16 steps

a new unit with x = 1 whose y is the old x. At the left end of the tape (level 0) the phase always completes,
since the blank is endless: a *main phase* `P 1 y w R` ends as `P (3y+1) 0 (w+2y) R`, turns into a wall of 6y+12
ones, and, if the trip to the right ends with `(10)^(3y+5) 11 000` at the left end, the next main phase is
`P 1 (3y+4) 2`.

**An example** (steps 4,305 to 5,625; `<A` events, the tape left of the head | right of it; `T^n` is `(10)^n`):

| step | left | right | what |
|---|---|---|---|
| 4,305 | blank | `T^43 00 110 0 1^30 0`, `0 T^4 110 0 1^3 0`, ... | level 0 has y = 0 |
| 4,864 | blank | `T^47 111 00 1^32 0` ... | three more visits of the left end |
| 4,967 | `1^96` | `1 0 1^34 0` ... | the turn: wall of 96 ones |
| 5,009 | `1^95 0011 0^31` | `1 0 111 0 T^3 110 0 1^3 0` ... | level 1 starts, gap 31 |
| 5,100 | ... `0^18` | `T^5 111 00 1^2 0`, `0 T^2 110 0 1^5` ... | level 1 has y = 0 too |
| 5,119 | ... `0^17 1^12` | `1 0 1^4 0` ... | its turn: level 2 starts with a gap of 1 |
| 5,173 | ... `0^15` | `T^5 11 0000`, `1 0 11 0000 110 0 1^7` | back at level 1 |
| 5,205 | ... `0^11` | `10 000 T^4 110 0 1^2 0` ... | the return: level 1 is the unit x = 1, y = 4, w = 2 |
| 5,276 | ... `0^2` | `T^5 110 T^3 110 0 1^4` ... | the gap of level 1 is used up |
| 5,425 | blank | `T^47 11 000`, `1 00 T^6 00 T^2 110 0 1^6 0` ... | back at level 0 |
| 5,625 | blank | `10 000 T^46 110 0 1^2 0` ... | the return: main phase y = 46 |

**Main phases.** The phases at the left end that start with x = 1:

| # | step | y |
|---|---|---|
| 1 | 173 | 4 |
| 2 | 1,225 | 14 |
| 3 | 5,625 | 46 |
| 4 | 42,717 | 142 |
| 5 | 372,173 | 430 |
| ... | | y -> 3y + 4 |
| 17 | 101,751,156,863,558,057 | 229,582,510 |
| 18 | 1,215,921,296,438,434,289 | 488,413,207 |
| 19 | 4,724,209,949,575,115,755 | 1,465,239,625 |
| ... | | y -> 3y + 4 |
| 37 | 6.236·10^35 | 567,663,852,794,517,601 |

From the second on y -> 3y + 4, **except from 17 to 18**: 488,413,207 = 3·229,582,510 + 4 - 200,334,327. In that
trip the unit of level 1 did not stop when its gap was used up: it went on against the wall of level 0 with the
slower cycle, 200,334,327 times, each time taking one pair of the wall for itself. So y -> 3y + 4 is not a law of
the machine, and the previous closed form for y_n is wrong after n = 17.

**Where units meet: the table of left turns.** How a unit is entered, how it freezes when the gap runs out, and when
it goes on against the wall depends on a few cells at the joints: the gap left over (0 to 5 cells), w = 2 or 3,
x = 0, and so on. `py/meet.py` writes all of it as one table. A *frame* is the tape right after a left turn (E reads
0, writes 1 and moves left in state A), written as runs of `0`, `1` and `10` in a canonical form (the pairs `10` in
maximal runs `(10)^n`, n >= 2). A *rule* is a pattern on the runs nearest the head (each run an exact length 1 to 3,
or any length from 4 on, of a fixed parity for runs of 0s and 1s; the rest of the tape anything, or blank where the
pattern says so) and the frame of the next left turn, found by a symbolic run (`bbtools.symtm`) and proved in Lean
for every length and every tape beyond the pattern (`lean/Meet.lean`, 134 theorems `meet_000` ... `meet_133`).
A rule looks at most at 8 runs on each side.

| rule | frame | next frame | steps | used (to 5.1·10^36) |
|---|---|---|---|---|
| 13 | `L 0^(2a+4) A> 0 1 000 R` | `L 0^(2a+1) A> 0 (10)^2 11 0 R` | 9 | 3,639,340 |
| 30 | `L 0^(2a+4) A> 0 (10)^(b+4) 0 R` | `L 0^(2a+1) A> 0 1 0 1 (01)^(b+4) 1 R` | 4b + 21 | 2,089,763 |
| 131 | `L 1^(2a+4) 00 1^(2b+5) A> 1 (10)^(c+4) 11 00 R` | `L 1^(2a+3) A> 11 0 1 (01)^(b+1) 1 0000 1 (01)^(c+2) 1 00 11 R` | 2b + 4c + 32 | 2,901 |
| 133 | the same with `11 000 R` | the same with `... 1 00 11 0 R` | 2b + 4c + 32 | 2 |

Rule 30 is half of a cycle (it uses three of the blank cells left of the unit); rules 131 and 133
are the slower cycle of a unit against the wall left of it, at a joint deep in the tape (the same move at the left
end, rule 132, is the one that broke y -> 3y + 4 from main phase 17 to 18). Most rules come in several versions that
differ only in a short run next to the pattern (rule 133 is rule 131 with `000` instead of `00` after the unit).

Every frame of the run, up to 5.1·10^36 steps, is an instance of a rule of the table or the start of a phase jump of
`c/macro.c` (proved as `phase_gap`, `phase_ones`): 35,612,656 frames without a jump, 2,732,365 jumps, 1,515
different *signatures* (the kinds and length classes of the 10 runs nearest the head on each side, which is all a
rule's pattern looks at). So every move of that run is an instance of a theorem. New rules keep appearing, rarely:
93 rules are needed by 10^6 steps, 131 by 2.6·10^8, the next at 1.3·10^14 (rule 131), 1.2·10^18 (rule 132) and
8.1·10^32 (rule 133). There may be more beyond 5.1·10^36, so the table is not yet a closed macro machine.

An attempt to close it: abstract each run to its length class and each side of the tape to its set of n-grams of
abstract runs, and apply the table to the abstract frames until nothing new appears (as
`bbtools.listframe.NGramClosure` does for runs of single cells). For n = 3 to 6 this reaches abstract frames that
halt, made of a left side and a right side that never occur together: n-grams forget how the two sides of a frame
and the levels of the tape fit together, so this abstraction is too coarse to prove anything.

Refined on 5 December: seeded only from frames after 10^12 steps (so the small shapes of the first phases stay out),
with longer n-grams and run lengths kept modulo more than 2 (a cycle uses six blank cells, so a gap's length modulo 6
matters). Lengths of 0s mod 6 alone, 6-grams: a halting abstract frame within minutes. 0s and 1s mod 6, pairs mod 3,
6-grams: a halting abstract frame after 1.6 hours and 14,381 abstract frames, reached by a 17-step abstract path
from a seed extended by n-grams (`jobs/1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC-closure-z6o6t3-n6`, RESULT.txt in
its last generation). 0s mod 12, 1s mod 4, 8-grams: no halting frame in 2.1 hours, but 24,383 abstract frames and
the n-grams of the right side still growing when it was stopped (`...-closure-z12o4t2-n8`). Neither closed; a
language that can close has to describe the levels themselves, not stretches of runs.

**Halting.** The only missing transition is F reading 0. F is entered only from E reading 1, and E only from D
reading 0. So a halt is a left sweep (C keeps a cell, D turns a 1 into 0, alternately) that finds `0 1 0` just left
of a cell C passed: for example a sweep arriving in C on the right end of `(10)^2 1^m` with m odd. With m even
the same sweep passes. Whether it halts is a question about the parities at the joints of the units.

## Status

Open.

**Lean (kernel)** — nothing here depends on `native_decide`:
- `cyc_ee`, `cyc_eo`, `cyc_oe`, `cyc_oo` (`lean/Rules.lean`), `cycle`, `phase` (`lean/Phase.lean`): the cycle and
  the phase at the left end of the tape.
- `g_cycle`, `g_q`, `g_turn`, `g_ret` (`lean/Gap.lean`, written by `py/gen_gap.py` with `bbtools.symtm.prove`): the
  four rules above with any tape on both sides.
- `meet_000` ... `meet_133` (`lean/Meet.lean`, written by `py/meet.py lean` from `py/meet_table.json` with
  `bbtools.symframe`): the 134 rules of the table of left turns, each for every length of its variable runs and any
  tape beyond its pattern.
- `lean/Levels.lean`: `cycle_gap`, `phase_gap` (k cycles with 6k blank cells, closed step count); `cycle_ones`,
  `phase_ones` (k+1 cycles against a wall of 2k+2 ones, in (k+1)(8x+4y+24) + 6(k+1)² steps, ending on the cell left
  of those ones, whatever it holds); `turn`; `ret`; `main_to_turn` (`P 1 y w R` reaches the wall of 6y+12 ones in
  `pcost 1 y + 42y + 74` steps); `main_from_ret` (`A>0 (10)^(x+1) 11 000 R` at the left end reaches `P 1 x 2 R`).

**Lean (native_decide)** (`lean/Reach.lean`, written by `py/gen_reach.py`):
- `reach_173`, `reach_1225`, `reach_5625`: blank tape reaches `P 1 4 2 R0`, `P 1 14 2 R1`, `P 1 46 2 R2`.
- `turn_173`, `turn_1225`, `turn_5625`: each of these phases reaches its wall (36, 96, 288 ones) at steps 735,
  4,967 and 38,359; `phase_493`.

The bounded runs of `lean/Blank.lean` (no halt in 10^7 steps) are as generated.

**Computed (trusted)**: `c/macro.c` keeps the tape as runs of 0, 1 and `10`, crosses a run in one move with the
machine's six shift rules, and jumps over k cycles of a unit (the two rules of `phase_gap` and `phase_ones`).
It runs 5,135,031,925,650,943,510,945,361,186,015,609,585 steps (5.1·10^36, 37 main phases, 495 million moves,
8 seconds) without a halt; its counters are 64-bit, which is the limit. `py/test_macro.py`: the whole tape equals
the plain simulator's at 20 stops up to step 2,971,093; the main phase starts (step, y, a fingerprint of the tape)
equal the plain simulator's up to 3.3·10^6 steps; with and without phase jumps they agree up to 10^15 steps (and, in
a four-minute run not part of the test, up to 1.3·10^18, which includes the odd phase 18). `c/phases.c` is the
plain simulator of the first pass (2·10^11 steps).

**Computed (trusted): the table covers the run.** `py/meet.py check 36` runs `c/macro.c` with its option `sig` (each
frame's signature computed in C, one frame per new signature printed, the signature recomputed in Python and
compared) and matches the first frame of each of the 1,515 signatures against the table: every one of the 35,612,656
frames without a phase jump up to 5.1·10^36 steps matches a rule (40 seconds). `py/test_meet.py`: `canon` keeps the
cells and is idempotent; for the first 2·10^6 steps the frames `c/macro.c` prints equal the plain simulator's tapes,
and each rule's end, with the values of its variables put in, equals the next frame cell for cell.

**Heuristic**: the table of main phases beyond the third, the account of the trip from phase 17 to 18, the
example.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC/lean/check.sh
python3 holdouts/1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC/py/gen_rules.py      # rewrites lean/Rules.lean
python3 holdouts/1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC/py/gen_gap.py        # rewrites lean/Gap.lean
python3 holdouts/1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC/py/gen_reach.py      # rewrites lean/Reach.lean
python3 holdouts/1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC/py/test_macro.py     # macro.c against the plain simulator
python3 holdouts/1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC/py/meet.py check 36  # every frame matches a rule (40 s)
python3 holdouts/1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC/py/meet.py lean      # rewrites lean/Meet.lean
python3 holdouts/1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC/py/meet.py show      # prints the table
python3 holdouts/1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC/py/test_meet.py      # frames and rules, cell for cell
gcc -O2 -o macro holdouts/1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC/c/macro.c && ./macro 36
```

## Layout

| path | what it is |
|---|---|
| `lean/Machine.lean`, `lean/Blank.lean` | the machine and bounded runs (generated) |
| `lean/Rules.lean`, `lean/Phase.lean` | the cycle and the phase at the left end (first pass) |
| `lean/Gap.lean` | cycle, wall cycle, turn, return with any tape around them (generated by `py/gen_gap.py`) |
| `lean/Levels.lean` | `U`, `QC`, `PG`; the phases with closed step counts, `turn`, `ret`, the two level-0 corollaries |
| `lean/Reach.lean` | blank tape to the first three main phases and their turns (generated by `py/gen_reach.py`) |
| `lean/Meet.lean` | the 134 rules of the table of left turns (generated by `py/meet.py lean`) |
| `c/macro.c` | run-length simulator with phase jumps; `emit` prints the frames, `sig` their signatures |
| `py/test_macro.py` | its tests |
| `py/meet.py` | the table of left turns: canonical frames, fitting rules with `bbtools.symtm`, the coverage check, the Lean file |
| `py/meet_table.json`, `py/meet_sigs.json` | the table (patterns, symbolic start and end, steps, uses, first use) and the signatures of the run to 5.1·10^36 with their rules |
| `py/test_meet.py` | tests of `py/meet.py` against the plain simulator |
| `c/phases.c` | plain simulator printing the main phase starts |

## Pages

- [`pages/holdouts/1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC/explainer.html`](../../pages/holdouts/1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC/explainer.html)
- [`pages/holdouts/1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC/proof-status.html`](../../pages/holdouts/1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC/proof-status.html)

## For later

1. Close the table of left turns: find a language of frames that contains the start, on which the table has a rule
   for every frame, and that the rules map into itself. Then the machine never halts (every frame has a next one),
   and the table is the macro machine on the list of units. Per-side n-grams of abstract runs (n <= 6) are too
   coarse (see "Where units meet"); the language has to know the levels: a list of walls with their gaps on the
   left, a list of frozen units `(10)^x 00 (10)^y 110 0 1^w` with their joints on the right, and how the two
   lists' lengths go together.
2. The variants: most rules differ from another only in a short run just outside what the move needs (rule 133 is
   rule 131 with `000` for `00`). Proving each rule once for every length class of those runs (fit on all classes,
   not only the ones the run met) would give a table that cannot run short at a variant.
3. Counters beyond 64 bits in `c/macro.c` to pass 5·10^36, and with them `py/meet.py fit` further.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB`](../1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB/README.md): rename A→E, B→A, C→B, D→C, E→D, F→F and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->
