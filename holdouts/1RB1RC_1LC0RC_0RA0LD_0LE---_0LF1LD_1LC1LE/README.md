# 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE

bbchallenge id 34590. One of the six-state holdouts whose halting from blank tape is open. Family: separators
on a lattice of `10`s, moving and colliding like particles (exp/sqrt), not solved.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RC |
| B | 1LC | 0RC |
| C | 0RA | 0LD |
| D | 0LE | --- |
| E | 0LF | 1LD |
| F | 1LC | 1LE |

## What it does

Write `a` for `10`. The tape is a long lattice of `a`s cut into blocks by *separators*: a single extra `0`
(`a^x 0 a^y`), or a *wall*, two separators side by side, written `0 0` or `0 1` depending on its phase.
None of the sweeps changes a block of `a`s: A crosses `a^n` to the right, D and E cross it to the left, each in
one go (the shift rules in `lean/Rules.lean`). Only the separators move.

**A bounce.** The head goes back and forth between the left end of the tape and the *first wall*; whatever lies
right of the first wall is frozen until that wall gets there. Number the single separators between the left end
and the first wall 1, 2, 3, ... from the left. One bounce (left end to the wall and back) does this:

* With an odd number of them: the left block gains two `a`s, every odd separator moves one `a` to the right,
  every even one stays, and the wall toggles `0 0` -> `0 1` -> `0 0` and moves one `a` to the right every second
  bounce, eating one `a` of the block after it (`lean/Bounce.lean`, `bounce_w00`, `bounce_w01`).
* With an even number: a new block `a` is written at the left end (which renumbers the separators, so the parity
  flips) and the roles swap: odd separators stay, even ones move (`bounce_even_w00`, `bounce_even_w01`).

These four theorems are proved by Lean's kernel for every number of blocks and every block length (at least 3):
the blocks between the left end and the wall are a `seqtm` sequence of any length, crossed by induction
(`lean/Seq.lean`). So per bounce the left end moves one `a` to the left, the moving separators one `a` to the right,
the fixed ones stay, and the wall creeps right at half that speed. The blocks between a moving separator and the fixed one
after it shrink by one `a` per bounce; those are the "counters that go up and down by one" of the first look.

**Collisions** (computed, from `c/seppos.c`). When a moving separator reaches the fixed one in front of it (the
block between them is used up), the two form a new wall, which becomes the first wall and freezes everything to
its right. When the first wall reaches the separator after it, the three cells merge into a single separator and
the next wall downstream becomes the first wall, unfreezing the stretch in between. Between collisions the motion
rule holds exactly: in the first 3·10^8 steps, all 18,678 bounces without a collision move the separators and the
wall as predicted (`py/spcheck.py`). When no wall is left, bounces run to the right end of the tape and add two
cells there; that is the only way the right side grows, which is why it grows like a logarithm, while the left
end gains one `a` per bounce, so the left side grows like the square root of the step count.

**Halting.** The only halting transition is D1. D is entered from C1 and E1, both moving left, so the machine stops
when it lands on a 1 just after one of them; for example `A> 1 1` (A meets two 1s side by side: A writes 1, C reads
the second 1 and moves left in D onto a 1). That needs a short block in the wrong place: random tapes of the same
shape (blocks of `a`s split by single 0s, `0 1` at the right end) halt within 10^5 steps in about 3 % of cases
when the blocks have length 1 or 2, and never in 1,600 trials with all blocks of length >= 3
(`py/random_tapes.py`). The run from blank tape is not fragile in the same way: lengthening or shortening a single
block of the real tape at step 10^6 by one `a` gave no halt within 2·10^7 more steps in 40 trials. Short blocks
appear in the run only next to the left end and in collisions.

**Far runs.** `py/accel.py` is an exact simulator: the macro machine of `bbtools.macro` (blocks of 2 cells, a whole
run crossed in one macro step) plus jumps over repeated periods of bounces (when three records of the tape at
bounces have the same block structure and the run lengths change by the same vector, the period is repeated as
often as every shrinking run allows). It agrees with the plain C simulator (`c/tapehash.c`, a hash of the whole tape)
at 10^6, 10^8, 10^9, 3.6·10^9, 2·10^10 and 5·10^10 steps. It ran 9.1·10^40 steps in 15 minutes without a halt; at
the end the tape was 3.8·10^20 cells wide, with 1,632 runs.

## Status

Open. Lean, all by the kernel:

* `lean/Blank.lean` (generated): the halting configurations (`step_none_iff`); no halt in 10,000 steps by the
  kernel, in 10,000,000 by `native_decide`.
* `lean/Rules.lean` (`py/gen_rules.py`): 9 shift rules for all n.
* `lean/Bounce.lean` (`py/bounce.py`, with `lean/Seq.lean`): the four whole-bounce rules above, for every list of
  blocks.

Computed: no halt in 9.1·10^40 steps (`py/accel.py`, checked against C up to 5·10^10); the separator motion between
collisions (all 18,678 collision-free bounces in 3·10^8 steps). Trusted: no halt in 10^9 steps (`tools/c/triage.c`).

Closed tape languages: windows of K <= 10 cells do not close without halting (for K = 9, 10 the right automaton is
all windows); windows of K <= 6 *letters* (cells, and runs of `10` of length 1, 2 or >= 3; `py/tctl.py`) close but
allow halts next to rows of blocks of length 1.

## For later

* Write the collision rules as `symtm` theorems (a moving separator meeting a fixed one; a wall meeting the next
  separator, in both phases; births next to the left end; the wall-free bounce to the right end) and check that they
  and the four bounce rules cover every configuration the run reaches. Then the run is a deterministic particle
  system on positions, and the question becomes whether a collision can ever produce the short-block pattern that
  halts.
* The perturbation experiment suggests an invariant on the order and spacing of separators rather than on exact
  lengths. A closed language over letters (`py/tctl.py`) with a smarter alphabet (separators and walls as letters,
  block lengths only as 1, 2, >= 3) and windows that see the left end may close; K = 8 letters needs a faster search
  than the Python one. *Tried on 14 December 2026: it cannot close with coarse block lengths; see "Walls meeting
  walls" below.*

## Walls meeting walls (14 December 2026)

**How it halts.** The halt needs one event: the first wall, eating its way right, reaches the *next wall* with no
single separator in between, and that wall was frozen in phase `01`. The two walls merge into `0001`, which the next
bounce turns into `0 a 1` (a lone `1` after a block of length 1), and the next left sweep that reaches it stops in D on
a 1. A frozen wall in phase `00` merges with the first wall into `0000`, which becomes an ordinary wall: no harm. The
phase of the first wall itself does not matter. In random tests (`py/wwmeet.py`: random active blocks, a first wall at
gap 1 to 6 from a frozen wall, random frozen tail, 40 bounces of the exact bounce map) 1,367 of 1,408 meetings with a
`01` wall halt; in the other 41 the `0 a 1` debris is frozen behind a new wall before a sweep comes back. 1,478 of
1,499 meetings with a `00` wall end harmlessly; the 21 others meet a `01` wall later.

**The real run meets walls, and has been lucky.** A wall reaches the next wall only after a coincidence: the moving
separator next to the first wall catches it in the same bounce in which the wall reaches the single separator after
it, and the three merge into a wall that sits right before a frozen wall. `c/psim.cpp` simulates the run at the level
of separators: the bounce map is computed by the machine itself on a tape where every block longer than 12 is
shortened to 12 (sweeps never write inside a block, so blocks are followed by position), and two-bounce periods with
the same structure are jumped over. It agrees with the plain machine in every token and in the step count at 290
checkpoints up to 10^11 steps (`c/psim.cpp 558000 FILE`, with FILE the C-bounce tapes printed by a plain simulator) and
at all 19,128 bounces of the first 3·10^8 steps (`py/psim.py`). Up to 10^14 bounces (3.5·10^27 steps) the first wall
met the next wall 3 times: at bounce 19,686 (step 3.4·10^8) and at bounces 7.24·10^11 and 7.27·10^11 (steps
5.6075·10^23 and 5.6076·10^23). All three frozen walls were in phase `00`. The same run continued to 2.4·10^16 bounces
without another meeting. Frozen walls in general are in phase `01` about 27 % of the time (every 7th bounce of the
first 2·10^10 steps), so three harmless meetings in a row is not yet evidence of a law.

**No coarse invariant exists.** Changing one block of the real tape by two `a`s is enough to halt: at the bounce at
step 100,774,289, shortening the 18th block from 9 to 7 `a`s makes the machine halt 286,863,009 steps later
(`c/pert.c`; the halt is confirmed by a second, plain simulator started from the dumped tape). The perturbed run's
first wall eats a frozen gap down to `01 1 01` and halts through `0001`. Of 185 such one-block changes (by -2, -1, +1
or +2, at steps 10^6 to 10^8, each run for 3·10^8 more steps) this is the only halt. So any set of tapes that contains
the real tape at that bounce and cannot tell a block of 9 from one of 7 contains a halting run: closed languages over
particle words with block lengths "exact below T, then >= T" (T <= 7), or with lengths mod 2, cannot work. The search
confirms it: `py/pword_closure.py` (n-grams of particle words, n = 3 to 6, T = 4, 8 or 16, lengths mod 1, 2 or 4,
letters marked active or frozen) meets a halting word within 7 to 21 rounds every time, always through a first wall
that meets a frozen `01` wall; letter windows at the cell level (a C++ port of `py/tctl.py`, K = 6 and 7 letters,
T = 3) close only with 41,339 and 196,812 halting abstract configurations.

**What a proof would need.** An argument about the orbit, not a closed shape: that the first wall never reaches a
frozen wall in phase `01`, i.e. that the coincidence above never lines up with a `01` wall. This puts the machine in
hazard class H, like the three (1110)^n particle machines.

## Phase law for exposed walls (14 December 2026, later)

A wall can only run into a frozen wall that sits right behind another wall, with no single separator in between
(call that frozen wall *exposed*). `c/wallmeet.cpp` is `c/psim.cpp` with arbitrary-size integers, earlier jumps (as
soon as no block shorter than 3 changes; same tokens and step counts at every checkpoint up to 10^11 steps and the same
tape at 10^14 bounces as before, 6 times faster), checkpoints for the longrun tool, and an `EXPOSE` line each time a
frozen wall becomes exposed. Run as the longrun job `1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE-wallmeet2`:

* Up to 6.5·10^20 bounces (9.1·10^40 steps, as far as `py/accel.py` went) every exposed frozen wall was in phase
  `00`: about 200 exposures and meetings, none in phase `01`. Walls frozen behind a single separator are `01` about
  40 % of the time, so this is not chance.
* It is nearly a law of the dynamics, not only of this orbit: in 92 runs from real tapes with one block changed by
  ±1, ±2 or ±4 (`py/pexp.py`, 10^12 bounces each) there were 2,663 exposures in phase `00` and 1 in phase `01`, and that
  run halted (block 9 between two frozen `00` walls shortened to 5 at bounce 2,050; an `01` wall is exposed at bounce
  259,142,186 and the machine halts 95 bounces later).
* So the hazard per meeting is far below the 27 % of the coin model: in perturbed runs about 1 exposure in 2,700 is
  `01`. A proof would need the reason: a relation between exact lengths, set up when a wall freezes and when the
  triple merge (a separator catching the first wall in the bounce in which the wall reaches the next single) exposes
  the wall behind, that forces phase `00`. A newly formed wall is always `00` at birth; parities of the gaps around it
  do not decide the phase of the wall frozen behind it (3·10^6 bounces checked), so the relation is not a simple parity.

## Why the exposed walls are 00 (15 December 2026)

Half of the phase law is structural, the other half is luck.

**The structural half.** A wall is born in phase `00` when a moving separator meets a fixed one, and only the first
wall changes phase (frozen walls are not visited). So a wall that has never been the first wall is in phase `00`. When
two pairs of separators with equal gaps collide in the same bounce (common, since all shrinking gaps shrink by one per
bounce), two newborn walls end up side by side: the frozen one is exposed and is in phase `00`. In the real run, 161
of the 168 exposures up to 6·10^20 bounces (8.8·10^40 steps) are of this kind (`c/wallmeet.cpp` now tags each
exposure `never` or `wasfirst`). These are simulation facts; the collision rules are not in Lean yet.

**The other half.** A wall that has been first (`00` or `01` when it froze) can only be exposed by a triple merge: the
wall born in front of it reaches the single separator before it in the same bounce in which the moving separator
behind catches it. In a local scan (new wall at gap x behind a moving separator and y in front of the single, 3 <= x, y
<= 13, both phases of the frozen wall) this happens exactly when x = y + 1, whatever the frozen wall's phase. At such
births in the first 3·10^6 bounces of the real run x - y is spread widely (x - y = 1 in about 2 %), with no visible
link to the phase. In perturbed runs (`py/pexp.py`, 320 runs from real tapes with one block changed by ±1 to ±4,
10^10 bounces each) 10 of 56 triple-merge exposures were `01`, every one of those runs halted, and no run halted any
other way. The real run had 7 triple-merge exposures up to 6·10^20 bounces, all `00`: two distinct ones (bounces
7.24·10^11 and 7.27·10^11) and 5 recurrences of the second one's surroundings at about 2·10^20 bounces, where the run
rebuilds the same stretch of tape.

So there is no exact law to prove: a halt needs a triple merge in front of a wall frozen in phase `01`, which happened
in about 1 of 6 triple merges off the real orbit. The real orbit has had very few distinct triple merges, so it has not
had many chances. Still hazard class H; the hazard is now located precisely, but not ruled out.

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 5.60x10^23 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 1.09x10^10 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 7,120 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE 400
```

## Exact separator rules, and a run past 10^550 sweeps (27 December 2026)

The rules above are now one exact map on lists of gaps, collisions included, in the folder of [`1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE`](../1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE/README.md)
(same table, started in state B): `py/separators.py` checks them against the machine, and `c/wallev.cpp` runs them from one collision to the next. For the start of this machine, **no halt in the
first 10^550 sweeps** (before: 6.5·10^20 bounces); every wall met so far was `00` or `001`. The hunt is stopped at 4.5·10^9 collisions; its last state is kept (longrun job `1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE-wall-hunt2`).

**Other starts halt often.** Of 120 random starting lists (1 to 8 gaps of 1 to 40, 10^7 events each) 39 halted, after 10^3 to 10^85 sweeps, every one by a `00` wall
meeting a frozen `01` wall. Another 11,010 meetings of two `00` walls in these runs were harmless. For 12 starts with an early halt the raw machine was run cell by cell: it halted in the predicted sweep each time.
So nothing in the rules forbids a halt. Followed ten times longer (36 of them, to 10^130 to 10^270 sweeps), only two more halted,
at 10^87 and 10^107. So the number still running falls slowly, roughly like (log10 of the sweeps)^-0.2.
If the two real runs behave like these starts, each halts at some time with probability near 1, but every tenfold increase of the *exponent* catches only about a third of the runs that are left. This is a heuristic estimate.


## The hunt, continued with a faster simulator (27 December 2026)

[`wallfast.cpp`](../1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE/c/wallfast.cpp) applies the same rules as `wallev.cpp`, but keeps the gaps in chunks of up to 256: a bounce then changes one number for a
whole chunk (gaps in even places grow, those in odd places shrink, all by the same amount). It handles about 10^6 collisions per
second, five times as many as before. Checks: after 3·10^7 collisions from blank tape, and after another 1.4·10^7 from a state saved
at 4.1·10^9, it has exactly the same list as `wallev.cpp`; on 60 random starting lists it gives the same result, ten of them halts.

**No halt in the first 10^890 sweeps** (1.53·10^10 collisions; before: 10^550). Every wall met so far was `00` or `001`. The last
state, 0.8 GB, is kept in the longrun job `1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE-wall-hunt3`; the hunt is stopped there because larger states
do not fit the project's storage. This is a trusted computation, not a proof.
## A long run in Lean: no halt in 10^70 steps (27 December 2026)

`lean/GapsRun.lean` (`no_halt_70`, `native_decide`, `lean/check_gaps.sh`, about 3 minutes) follows the run from blank tape for
10^70 steps (Lean had 10^12). The tape is a list of irregular spots and of the alternating stretches `0101...` between them. The
head crosses a stretch in a fixed rhythm, and what it does at a spot depends only on the spot, the side, the state and a few
cells around it, so each meeting is run once and remembered. When the last meetings repeat the ones before them, the cycle is run once
more with the lengths of the stretches as variables, and then all the cycles that the lengths allow are done at once.

The program is `tools/lean/TM/Meet.lean` and `TM/MeetFind.lean`, the ideas of `tools/c/meetrun.cpp` with a proof for every move,
for every machine (`move_ok`, `jump_more`, `far_sound`, kernel). Only the choice of the meetings and cycles is unproved, and a
wrong choice can only make the check fail. A bounded run says nothing about later steps.

## How often a round ends in a halt (28 December 2026)

Now and then all walls are gone and the tape is one list of gaps with single separators. [`rounds.py`](../1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE/py/rounds.py) cuts a run into rounds at these moments (moments
close together count once). From blank tape 14 rounds begin in the first 10^232 sweeps, the last one beginning with 114,975 gaps.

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

- [`pages/holdouts/1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/explainer.html`](../../pages/holdouts/1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/explainer.html)
- [`pages/holdouts/1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/proof-status.html`](../../pages/holdouts/1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/lean/check.sh
python3 holdouts/1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/py/accel.py 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE 2 L 6e10 --hash 1e9 2e10 5e10
gcc -O2 -I tools/c -o tapehash holdouts/1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/c/tapehash.c && ./tapehash 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE <the step counts accel.py printed>
g++ -O2 -std=c++17 -o psim holdouts/1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/c/psim.cpp && ./psim 1e14   # wall meetings to 10^14 bounces, 90 s
gcc -O2 -o pert holdouts/1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/c/pert.c && ./pert 100774289 18 -2 300000000   # halts
g++ -O2 -std=c++17 -o wallmeet holdouts/1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/c/wallmeet.cpp -lgmpxx -lgmp && env THR=-2 MC=6 ./wallmeet 1e20   # needs libgmp-dev
(cd holdouts/1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/py && python3 wwmeet.py && python3 pword_closure.py 5 8 2 1)
gcc -O2 -I tools/c -o seppos holdouts/1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/c/seppos.c && ./seppos 1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE 300000000 0 > sp.txt && python3 holdouts/1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/py/spcheck.py sp.txt
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE`](../1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE/README.md): rename A→C, B→A, C→B, D→D, E→E, F→F and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->
