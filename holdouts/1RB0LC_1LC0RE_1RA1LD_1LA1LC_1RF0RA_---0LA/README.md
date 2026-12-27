# 1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 149962, group G08, family F08 (a counter beside a chaotic edge). Whether it halts from blank tape is
**open**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1LC | 0RE |
| C | 1RA | 1LD |
| D | 1LA | 1LC |
| E | 1RF | 0RA |
| F | --- | 0LA |

## What it does

**A small irregular zone at the left end, and a long regular body.** At the left end of the tape sits a *zone* of
about 300 to 500 cells with no visible order. Everything right of it, all the way to the right end, is one word of
period 10, `1011011011` (seen at rest), repeated: at step 10^9 the body is 19,860 of the tape's 20,246 cells. The head
shuttles between the zone and the right end:

- A **round trip** goes from the zone out through the body to the right end, adds one cell there and comes back. On
  the way the body is rewritten into two other forms of the same word and back, and it ends up shifted right by one
  cell. Lean proves that a round trip gives the same cells next to the zone **whatever the length of the body**
  (`trip`: 70n+143 steps through n+1 words), using one crossing rule each way (`body_right`, 58 steps a word with
  the word `010` travelling along; `body_left`, 12 steps a word).
- Between round trips the head works inside the zone. Now and then it extends the tape on the left: from step 554
  on, always in bursts of exactly 30 new cells (30, 60, 90 or 120). From step 664,330 on, the right end grows in
  bursts of a multiple of 7 cells between two left bursts (7 to 224 in the first 10^9 steps).
- Each round trip moves the boundary between zone and body by a few cells (in a burst of seven trips: +5, −4, +6,
  −2, −4, −1, −3, so the zone loses three cells to the body); the left bursts give it back. The zone's width wanders
  but has stayed between about 150 and 630 cells.

**The zone is a counter too.** Its last 68 cells (`LOW` in `py/rules.py`) are the same at the start of every
*cycle* of seven round trips. In each cycle the trips turn back 8, 43, 23, 15, 13 and 9 cells left of the zone's right
edge, and the seventh, the *carry*, goes deeper into the rest of the zone, U (tens to a few hundred cells). Lean
proves the first six trips and the start of the carry for every U and every body length (`cycle`: 432n+2239 steps,
the head entering U in state D with the same cells on its right). From one cycle to the next U loses exactly three
cells at its right end, which turn into body; when a carry gets through all of U, the tape grows on the left by
30 cells (sometimes 60, 90, 120 or 150: one cycle per 30 cells) and U gains them. Read in three-cell words from the
right, U is runs of `101`, `011`, `110`, `100`, `001`, `010`, `111`, like the digits of a counter, but the higher
digits show no period: the last six cells of U take only three values at cycle starts, in no periodic order.
(`py/cycles.py`, 26,443 cycles up to right record 200,000.)

So the machine is a counter whose low digit is a fixed seven-trip cycle and whose higher digits, a few hundred
cells, change chaotically, beside a mirror (the body) whose length does not matter. The tape grows on both sides
like the square root of the time.

```
cells from the left end at a right record (step 976,834,360, 20,246 cells):
  zone: 387 cells, irregular, ends ...10011011100110011001001101101110110110111
  body: (1110110110)^1984 1110110110 11  B> 0      (the form the body has when the head reaches the right end)
```

## The zone model

Because a round trip does not depend on the body's length, the body can be kept short. `c/zonemodel.c` runs the
machine and, at every right record, cuts whole words out of the body so that 31 remain. Checked against the real
machine on the first 30,000 right records (4.55·10^9 steps): the zone, the state and the exact step count (the cut
run's steps plus 70 per cut word per round trip) agree at every 1,000th record; with the `check` option the program
also verifies at every right record that the right end has the form `trip` ends with. It runs about as fast as the
real machine's first 10^8 steps, whatever the time: 10^7 right records take a few minutes.

## The higher digits

`c/cyclemap.c` turns the zone into a map on its upper part: from a cycle start `U LOW 11 body B> 0` it runs the real
machine through the seven trips of one cycle and reads off the next cycle start `U' LOW 11 body' B> 0`. Iterated from
the first cycle start of the run (right record 293, step 738,417), it gives exactly the upper zones that
`c/zonemodel.c` finds at its cycle starts (all 26,443 up to right record 200,000, in order), at about 18,000 cycles a
second. `py/digits.py` reads 10^6 cycles of it (about 7·10^6 right records):

- **The shape of U.** U is always `11` followed by three-cell words: 7 words (all but `000`), and only 34 of the 49
  pairs of neighbouring words occur; `000` does not occur anywhere in the 1,001 sampled U (every 1,000th).
- **A carry.** The seventh trip enters U from the right in state D. A front moves left one cell a step (C and D
  pass `11` unchanged and turn `101` into `011`), leaving behind a dense region of runs of 1s; at a `00` (A reading
  a 0) it stops and sends the head back right for a while (a bounce of a few cells up to a few hundred) before going on. Where the
  front finally turns, a wave goes right and turns the dense region back into a sparse one. The front always gets at
  least 44 cells deep; half of the carries get 100 cells deep, 7% get 300 deep. When the front reaches the left end
  of the tape, the tape grows there by 30 cells (in 10^6 cycles: 30 cells 43,496 times, 60 cells 21,794 times, up to
  210 cells once in one cycle).
- **A restoring drift.** The deeper a carry has to go, the rarer it is, so a long U rarely grows and a short one
  often does. Chance of a left burst in a cycle, and mean change of U's length per cycle (U loses 3 cells per cycle and
  gains the cells added on the left):

  | length of U | 200–224 | 250–274 | 300–324 | 325–349 | 350–374 | 400–424 | 450–474 |
  |---|---|---|---|---|---|---|---|
  | chance of a burst | 0.270 | 0.146 | 0.078 | 0.056 | 0.039 | 0.015 | 0.006 |
  | mean change per cycle | +9.8 | +3.8 | +0.4 | −0.7 | −1.4 | −2.4 | −2.8 |

  The drift crosses zero near 320 cells, the length of U averages 330, and in 10^6 cycles it stayed between 143 and
  551. This is why the zone stays a few hundred cells wide while the tape grows without bound.
- **The second digit.** Above `LOW`, the last 21 cells of U take six values at cycle starts (a seventh once in 10^6
  cycles). They run around a loop of three cycles or a loop of four, and the choice is made at one value,
  `001101100100110010010`. In 98.4% of the choices it is read off one word: if the cells 46 to 48 from U's right end
  are `110`, the three-cycle loop follows, if they are `011`, the four-cycle loop. With the last 120 cells all choices
  in 10^6 cycles are determined (with the last 84, all but one).
- **No third digit in sight.** Between two four-cycle loops come 1, 2, 5, 6, 8 or 9 three-cycle loops, in no
  periodic or Sturmian order: that sequence has 6, 19, 42, 83, 154, ... distinct factors of length 1, 2, 3, 4, 5, ...
  (about 1.6 times more for each extra letter). Above the second digit the counter does not have digits with a fixed
  rule; the branch of each level depends on the dense or sparse phase of the region the front meets next.

**The content of the zone does not seem to matter for halting.** `py/randzones.py` starts the zone model from
`w LOW 11 body B> 0` with w uniformly random (not a zone the machine could have made): 1,000 random w of length below
400, 20,000 right records each (about 2,800 cycles), and 100 random w of length up to 20,000, 20,000 right records each:
no halt. A single cycle from 20,000 random U: no halt either. Without `LOW` and the body the machine is not safe: in
state B at the right end of 400 random cells with blank tape to its right it halts within 20,000 steps in a quarter of
the tries. So a proof could leave U unknown and look only at what the machine writes: the front's output, the bounces
and the return wave. A first try fails: closing the set of right halves of the tape under the machine's steps with the
left side unknown (right n-grams up to n = 24) reaches a halting configuration, because a bounce reads back cells
the head wrote on its left. NGramCPS with windows 6/14, 8/20, 20/8, 4/4 with 3-step history and 5/5 with LRU history
leaves the machine open too.

## Halting

Only F reading a 0 halts. F is entered from E on a 0, E from B on a 1 and B from A on a 0, all moving right, so the
halt is a rightward run `A> 0 1 0 0` (Lean: `halt_A`, `halt_B`, `halt_E`). The body never contains two 0s side by
side, so a halt can only happen in the zone or at its border. **Whether the machine halts is whether the zone ever
does.**

## What is proved, and where

- `lean/Blank.lean` (generated): the halting configurations; no halt in 10^4 steps (kernel) and 10^7 (`native_decide`).
- `lean/Rules.lean` (kernel, written by `py/rules.py`): the crossings `walk_A`, `walk_C01`, `walk_C110`; the body
  crossings `body_right`, `body_left`; the round trip `trip` for every body length; the low digit's cycle `cycle`
  for every upper zone and body length; the halting situations
  `halt_E`, `halt_B`, `halt_A`.
- Trusted computation (our C and Python):
  - `c/zonemodel.c` with nothing cut: no halt in 2·10^11 steps; zone width at most 521 cells.
  - `c/zonemodel.c` with the body cut to 31 words: no halt up to 55,000,000 right records, which is 1.5·10^16 steps of
    the real machine (tape about 7.9·10^7 cells); largest zone 633 cells; no right record failed the check after the
    first 1,000, and the cut configuration never repeated (Brent's method).
  - `py/trip_check.py`: from real configurations (right records 3,000 and 20,000) one whole round trip run
    symbolically with the body length as a variable takes 70n + c steps and uses only `body_left` and `body_right`.
  - `py/cycles.py`: the seven-trip cycle of turning depths, the common last 68 cells of the zone at every cycle
    start and the loss of three cells of U per cycle, in all 26,443 cycles up to right record 200,000.
  - `c/visits.c`: in the first 2·10^8 steps the machine is in state F 5,702,121 times, always on a 1.
  - `c/cyclemap.c` and `py/digits.py`: the map from one cycle start to the next, exact against `c/zonemodel.c` on the
    first 26,443 cycles; 10^6 cycles without a halt; the shape of U, the carry depths, the restoring drift and the
    second digit above.
  - `py/randzones.py`: no halt from 1,100 random upper zones (20,000 right records each).

## What is open, next steps

- That *every* round trip has the form of `trip` (observed at every right record checked, not proved). With it,
  the halting question is exactly the zone model's, and Lean could state the reduction.
- The carry: what one pass of D into U does to U's three-cell words, and why a pass sometimes gets all the way
  through. That is the whole halting question in a system of a few hundred cells. The second digit is found (above);
  the higher levels have no fixed rule.
- Since random zones never halt, the most promising route is a closed set in which U is unknown: the front reads U
  once, cell by cell, and everything right of it was written by the machine. The set has to remember what a bounce
  wrote on its left (the right-halves-only search fails for that reason). `c/zoneclosed.cpp` tries exactly that:
  NGramCPS windows from the carry entry with U unknown, the body as one symbol entered only through Lean's `trip`,
  unvisited cells marked, and exact distances (up to a cap) to the unvisited part of U and to the body. It does not
  close: windows 4/8 to 10/20 either reach a spurious failure (a trip with the front only 2 cells deep, or A on the
  body) or pass 6-8·10^7 configurations. The windows forget where in the 77 fixed cells of `cycle`'s end and in the
  front's dense region the head is; a proof will need those regions described exactly, not by n-grams.
- The zone itself: a deterministic system of a few hundred cells with no visible order. If its width is bounded,
  the zone model is a finite system and must eventually repeat (non-halting) or halt, but the number of possible
  zones is far too large for a repeat to be seen. A useful next step is a model of the zone's left burst (30 cells
  each time) and of how far into the zone the head reaches between bursts.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA/lean/check.sh
python3 holdouts/1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA/py/rules.py     # rewrites lean/Rules.lean
gcc -O3 -o /tmp/zonemodel holdouts/1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA/c/zonemodel.c
/tmp/zonemodel 0 30000 1000 check > real.txt; /tmp/zonemodel 30 30000 1000 check > cut.txt   # columns 4 and 8 agree
/tmp/zonemodel 30 100000000 1000000 check                                                       # the long run
DUMP=3000 /tmp/zonemodel 0 3000 100000000 > /tmp/r.txt && python3 holdouts/1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA/py/trip_check.py /tmp/r.txt
TRIPS=1 /tmp/zonemodel 30 200000 100000000 | python3 holdouts/1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA/py/cycles.py
python3 holdouts/1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA/py/turns.py 3e6 50
gcc -O3 -o /tmp/cyclemap holdouts/1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA/c/cyclemap.c
/tmp/cyclemap iter 1000000 1000 | python3 holdouts/1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA/py/digits.py   # 1 minute
python3 holdouts/1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA/py/randzones.py /tmp/zonemodel 1000 20000 400   # 2 minutes
python3 holdouts/1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA/py/randzones.py bare 2000 20000 400
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LE_1LC1RD_1LA0RB_1RC1RB_1LF0LC_---0RC`](../1RB0LE_1LC1RD_1LA0RB_1RC1RB_1LF0LC_---0RC/README.md): rename A→C, B→A, C→B, D→D, E→E, F→F and exchange left and right; it is this table started in state B, in a mirror
- [`1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_---0LB`](../1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_---0LB/README.md): rename A→B, B→C, C→A, D→D, E→E, F→F; it is this table started in state C

<!-- end of related machines -->
