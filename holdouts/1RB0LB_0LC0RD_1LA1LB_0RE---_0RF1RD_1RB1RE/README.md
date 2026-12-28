# 1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE

bbchallenge id 37222.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LB |
| B | 0LC | 0RD |
| C | 1LA | 1LB |
| D | 0RE | --- |
| E | 0RF | 1RD |
| F | 1RB | 1RE |

## Status

**7 December 2026.** The counters are now read as a marker stack (`py/stack.py`, below), and the two alternating sweeps with two counters are kernel-checked rules (`lean/Rules.lean`). The machine is still open.

**Open.** The macro structure below is read off long runs (heuristic: not yet stated as rules or proved); no
decision. Lean (`lean/Blank.lean`): no halt in 10^7 steps; C (`tools/c/triage.c`): none in 10^9.

## What it does

The tape is a list of numbers written as `(01)^n`, separated by single 0s (with a few markers such as `10` and
`0^3 (10)^k`): late in the run, `0 (01)^7 0 (01)^25 0 (01)^12 0 (01)^187 0 (01)^88 0 (01)^592 ...`. The head sweeps
the whole list. Only a zone near the right end changes: there, every sweep moves a fixed amount between neighbours,
alternately up and down (`541 108 368 210 264` becomes `537 112 364 214 260`), and a marker travels through the zone
taking 10 from one counter and giving 10 to another per sweep. When a counter is used up the zone moves on and the
counters behind it freeze; most of the list (the left part) has not changed for millions of steps. The right end grows
by one new cell per sweep, so the width grows like the square root of the step count. The halt is D1.

## For later

Pin down the zone's rules (which counters trade, by how much, and what happens when one reaches 0) as a map on
the list; the halting configuration is probably a counter reaching 0 at the wrong moment.

## First look

Growth class **fixed/sqrt** (left: fixed, exponent 0.0; right: sqrt,
exponent 0.44). After 1,000,000,000 steps: 83,001 cells visited (101 left of the
start, 62,179 right), 41,479 ones.

- right, step 969,730,190: `0^2 1 0^2 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^3 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `
- right, step 985,363,399: `0^2 1 0^2 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0^3 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 `

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 2.66x10^23 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 1.31x10^10 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 7,201 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE 400
```

## Map (7 December 2026)

The counters `(01)^n` are grouped by markers `00`/`10`, and only the rightmost marker is active. Call its counters a, b1, ..., bk. Per sweep:

- a and b1 lose one in turn; b_i gains (−1)^i for 2 ≤ i < k; b_k gains 2.
- **E1:** an odd b_j that reaches 3 becomes a new marker, and a 4 is appended.
- **E2:** when a or b1 reaches 3 it is deleted with its marker, the marker before becomes active, and a 4 is appended.
- With no marker left the left wall acts as the marker (first at 1.398·10^9 steps).

`py/stack.py` checks this event by event: of 281 events between 9.2·10^8 and 4·10^9 steps the model reaches the same markers at 230 (counts within 13); the misses are transients, double events and the wall. The two sweeps with k = 2 are proved for every length: `sweep_k2a` (4b+4c+22 steps) and `sweep_k2b` (4b+4c+20 steps) in `lean/Rules.lean`. With four and six counters the same sweeps are proved too (`sweep_k4a`, `sweep_k4b`, `sweep_k6a`): the inner counters alternate +1 and −1 and the last gains 2. With three counters the sweep does not take this form; for every even k the sweep is now proved by induction: `sweep10` and `sweep00` in `lean/SweepAll.lean` cover a first counter, any list of pairs and a last counter (all counts at least 1), from the pieces in `lean/Pieces.lean` (`py/pieces.py`).

**Every kind of sweep (7 December 2026).** Read the tape as runs `(01)^n`, n ≥ 1, separated by gaps; the active gap is the last one that is not a single `0`. `lean/SweepAll.lean` proves one sweep (F at the right end to F at the right end) for any number of counters behind the active gap:

- even (`sweep_even`) and odd (`sweep_odd`; it stops one cell further right, leaving a new empty counter), and the sweep after an odd one (`sweep_after_odd`, `sweep_after_odd_even`);
- for each of six turns, `Turn b X Y`: at the gaps `10` and `00`, at `000`, `100` and `110` (left by events), and at the blank tape (`turn10`, `turn00`, `turn000`, `turn100`, `turn110`, `turn_wall`);
- with one counter, by twelve single rules (`single_*` in `lean/Pieces.lean`).

A counter that runs down to 0 just becomes a new gap, so the events E1/E2 above are these sweeps; no extra rule is needed. `py/sweepcov.py 1e9` checks that every one of the 41,282 sweeps in the first 10^9 steps is an instance of one of these theorems (about 2 minutes). **What is left to decide it.** The turn works the same for every gap ending in `00` or `110` (`turn0`, `turn11`, any tape beyond), so the only way a sweep can go differently is for C to find `01` preceded by `1` after a counter: the pattern `1101` on the tape. Every tape with `1101` that was tried halts within a few dozen steps, and none of the sweeps to 10^9 steps has one (`py/sweepcov.py` checks this too). Reading the rules (not proved), a `1101` can be made only when a counter runs out between two gaps that together read `1..0 1..` (for example `110` then `10`), or when C turns at a gap `11000`. Whether this ever happens depends on the counts, not just on the shapes:

- `tools/py/satctl.py` finds no regular invariant with automata of up to 10 states on each side (UNSAT), so a closed tape language is not enough;
- markers only one counter apart, the first ingredient, do occur (172 sweeps in the first 3·10^8 steps).

So the open step is an arithmetic invariant of the marker stack: no counter runs out next to a marker in a way that joins the gaps above.

The table is the mirror image of 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE, started in its state C. No decision.

## Exact separator rules, and a run past 10^766 sweeps (27 December 2026)

Read in a mirror, this is the table of [`1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE`](../1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/README.md) started in its state B. That folder describes the tape as blocks
`(10)^g` with separators between them: single `0`s that move, and walls `00` / `01`. Here are the rules for one sweep (left end to the first wall and back) as an exact map on the
list of gaps, `bounce` in `py/separators.py`:

- Let `s` be the number of single separators in front of the first wall. If `s` is even, a new gap 1 and a separator are added at the left end; if odd, `g0` grows by 2. Every second separator, the last one before the wall included,
  moves one block to the right, so the gaps change by +1 and -1 in turn.
- The first wall goes `00` to `01`, and `01` to `00` while it moves one block to the right. Without a wall, a separator and a gap 1 are added at the right end.
- A gap that reaches 0 joins its two separators: `0`+`0` is a new wall `00`, `0`+`01` is `001`, `00`+`0` is `000`, `00`+`00` is `0000`, `00`+`01` is `0001`.
- `001` becomes `011`, then `0`. `000` becomes `0`. `000r` becomes `0`, a gap of 1, and `r`.
- **When the first wall is `1`, the machine halts in that sweep.** A `1` comes from `0001`: a `00` wall that meets a frozen `01` wall.

Trusted computation: the rules agree with the machine cell by cell on all 42,990 sweeps of the first 3·10^8 steps of both runs and on more than 5 million sweeps of random lists. The only wall
met without a rule is `0011`, which never came up in either run (the simulator would stop there).

**Deep run.** `c/wallev.cpp` goes from one collision to the next (gaps in a balanced tree, integers of up to 16,000 bits). It agrees with plain simulation at 359 checkpoints up to 3·10^10 steps. From blank tape **there is no halt in the first 10^766 sweeps**,
so none in that many steps; the run before went to 2.66·10^23 steps. Every wall met so far was `00` or `001`. The hunt is stopped at 4.1·10^9 collisions; its last state is kept (longrun job `1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE-wall-hunt2`).

**Other starts halt often.** Of 120 random starting lists (1 to 8 gaps of 1 to 40, 10^7 events each) 39 halted, after 10^3 to 10^85 sweeps, every one by a `00` wall
meeting a frozen `01` wall. Another 11,010 meetings of two `00` walls in these runs were harmless. For 12 starts with an early halt the raw machine was run cell by cell: it halted in the predicted sweep each time.
So nothing in the rules forbids a halt. Followed ten times longer (36 of them, to 10^130 to 10^270 sweeps), only two more halted,
at 10^87 and 10^107. So the number still running falls slowly, roughly like (log10 of the sweeps)^-0.2.
If the two real runs behave like these starts, each halts at some time with probability near 1, but every tenfold increase of the *exponent* catches only about a third of the runs that are left. This is a heuristic estimate.


## The hunt, continued with a faster simulator (27 December 2026)

`c/wallfast.cpp` applies the same rules as `wallev.cpp`, but keeps the gaps in chunks of up to 256: a bounce then changes one number for a
whole chunk (gaps in even places grow, those in odd places shrink, all by the same amount). It handles about 10^6 collisions per
second, five times as many as before. Checks: after 3·10^7 collisions from blank tape, and after another 1.4·10^7 from a state saved
at 4.1·10^9, it has exactly the same list as `wallev.cpp`; on 60 random starting lists it gives the same result, ten of them halts.

**No halt in the first 10^1120 sweeps** (1.43·10^10 collisions; before: 10^766). Every wall met so far was `00` or `001`. The last
state, 0.8 GB, is kept in the longrun job `1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE-wall-hunt3`; the hunt is stopped there because larger states
do not fit the project's storage. This is a trusted computation, not a proof.
## A long run in Lean: no halt in 10^55 steps (27 December 2026)

`lean/GapsRun.lean` (`no_halt_55`, `native_decide`, `lean/check_gaps.sh`, about 2 minutes) follows the run from blank tape for
10^55 steps (Lean had 10^12). The tape is a list of irregular spots and of the alternating stretches `0101...` between them. The
head crosses a stretch in a fixed rhythm, and what it does at a spot depends only on the spot, the side, the state and a few
cells around it, so each meeting is run once and remembered. When the last meetings repeat the ones before them, the cycle is run once
more with the lengths of the stretches as variables, and then all the cycles that the lengths allow are done at once.

The program is `tools/lean/TM/Meet.lean` and `TM/MeetFind.lean`, the ideas of `tools/c/meetrun.cpp` with a proof for every move,
for every machine (`move_ok`, `jump_more`, `far_sound`, kernel). Only the choice of the meetings and cycles is unproved, and a
wrong choice can only make the check fail. A bounded run says nothing about later steps.

## How often a round ends in a halt (28 December 2026)

Now and then all walls are gone and the tape is one list of gaps with single separators. `py/rounds.py` cuts a run into rounds at these moments (moments
close together count once). From blank tape 14 rounds begin in the first 10^225 sweeps, the last one beginning with 116,379 gaps.

Of 700 random starting lists (1 to 8 gaps of 1 to 40, 3·10^6 collisions each) 174 halted. By the number of gaps at the start of a round, with rounds cut off by the limit allowed for (Kaplan-Meier):

| gaps at the start | rounds | halted | cut off | chance that the round halts |
|---|---|---|---|---|
| 1 to 31 | 2,431 | 15 | 0 | 0 to 1 % |
| 32 to 511 | 2,322 | 48 | 0 | 2 % |
| 512 to 1,023 | 631 | 40 | 0 | 6 % |
| 1,024 to 2,047 | 514 | 17 | 5 | 3 % |
| 2,048 to 4,095 | 586 | 25 | 56 | 4 % |
| 4,096 to 8,191 | 484 | 22 | 206 | 5 % |

So the danger does not fade as the numbers grow, as far as these starts reach. That fits the view that a run like this halts at some time. But the exponent of the
number of sweeps grows by a factor of only about 1.3 per round, and in terms of that exponent 8 % to 9 % of the runs halt while it doubles (from 10^20 to 10^40 and from 10^40 to 10^80 sweeps).
That is about 1 in 12, a little less than the 1 in 8 given on the status page before. A round takes a few hundred collisions per gap it begins with, and rounds get longer, so a deeper hunt has a small chance for a cost that keeps growing.
This is a heuristic estimate from other starts, not a statement about this one.

## Pages

- [`pages/holdouts/1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE/explainer.html`](../../pages/holdouts/1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE/explainer.html)
- [`pages/holdouts/1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE/proof-status.html`](../../pages/holdouts/1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE/lean/check.sh
```

The rules in `lean/Rules.lean` are written by `python3 holdouts/1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE/py/rules.py`, the pieces in `lean/Pieces.lean` by `py/pieces.py`; `lean/SweepAll.lean` is written by hand.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE`](../1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/README.md): rename A→B, B→C, C→A, D→D, E→E, F→F and exchange left and right; it is this table started in state C, in a mirror

<!-- end of related machines -->
