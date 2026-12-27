# 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB

bbchallenge id 140963, a six-state holdout of group G05 (growth class fixed/sqrt). **Open.** Between long
reorganising sweeps (resets) the tape is a list of digits that follows a simple exact rule; at a reset nearly every
digit moves up one level of a base-3 ladder (d becomes 3d - 2), and the resets grow very fast: the seventh runs from
step 9,477,912 to step 29,332,144,810 (direct simulation), the tenth to about 1.8·10^15 (accelerated run). Nothing
beyond the generated bounded runs is proved in Lean here; DeepMind's Lean reduction of the machine to a stack system
is compiled here and decides nothing by itself. Lean (kernel) proves the simple round trip for every digit list
(`lean/Round.lean`) and the reset map as a function on digit lists (`lean/Map.lean`); evaluated by the kernel along
the orbit, it shows **no halt in the first 10^95 steps** (101 resets, `lean/Run.lean`), and by compiled evaluation
no halt in the first 10^1966 steps (2,001 resets). The reset rule (`py/reset_sim.py`, now matched by the Lean map)
follows the orbit through 2,999 resets without a halt; it also shows how a halt can happen from other digit lists.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LF |
| B | 1LC | 1RF |
| C | --- | 1LD |
| D | 0LE | 0LB |
| E | 0RA | 0LA |
| F | 0RA | 1RB |


## What it does

**Halting.** C is entered only from B reading 0 (`1LC`), and C halts on a 0. So the machine halts exactly when B
reads a 0 with a 0 on its left (`0 B>0`).

**Digits.** Each time D reaches the left end of the tape, the tape is `D>0 1 1` followed by the words x = `0 1 1` and
y = `0 0 1 1`. Read it as a list of digits: the leading `0 1 1` is the first digit, and every y starts a new digit
whose value is 1 plus the number of x after it (`py/digits.py`). For example, at step 98,599:

    [1, 2^25, 4, 4, 10, 10, 40, 28, 1]

**The simple phase** (proved in Lean for every digit list, `lean/Round.lean`). From one left-end visit to the next, a digit 2 is inserted after the first
digit and the last digit loses 1:

    [1, d_2, ..., d_k, n + 1]  ->  [1, 2, d_2, ..., d_k, n]

This holds for 282 of the 289 transitions between consecutive visits in the first 10^10 steps (`py/digits.py check`). Each
visit is one round trip of the head over the tape, so the phase lasts n round trips.

**Resets.** When the last digit is 1, a long sweep rewrites the tape instead: the run of 2s at the front becomes a
run of 4s (one longer, in the last two resets), and the digits behind it change in a way not yet described:

| step | before | after |
|---|---|---|
| 127 -> 329 | [1, 2, 1] | [1, 4, 3] |
| 567 -> 1405 | [1, 2, 2, 4, 1] | [1, 4, 4, 4, 5] |
| 2409 -> 14687 | [1, 2^4, 4^3, 1] | [1, 4, 4, 14, 10, 28, 2] |
| 15460 -> 57674 | [1, 2, 4, 4, 14, 10, 28, 1] | [1, 4, 4, 10, 10, 40, 28, 26] |
| 98599 -> 679125 | [1, 2^25, 4^2, 10^2, 40, 28, 1] | [1, 4^26, 10, 84, 82, 153] |
| 1611037 -> 7691851 | [1, 2^152, 4^26, 10, 84, 82, 1] | [1, 4^153, 10, 38, 28^23, 82, 98] |

| 9477912 -> 29332144810 | [1, 2^97, 4^153, 10, 38, 28^23, 82, 1] | [1, 4^98, 10^78, 38, 28^73, 82, 528, 730^4, 2200, 23570, 19684^2, 16031] |

The seventh reset (7 December 2026: `tmrun` to 29,340,000,000 steps, 2 minutes) turns the tape into other words
(`0 1 0 1^4` repeated, at step 2.8·10^9), a counter of its own, and ends after 29,322,666,898 steps; the simple phase
then resumes. The reset lengths are 202, 838, 12,278, 42,214, 580,526, 6,080,814 and 29,322,666,898 steps.

## Status and evidence

**Lean** (`lean/Blank.lean`, generated): `step_none_iff` (kernel); no halt in 10,000 steps (kernel) and 10^7 steps
(`native_decide`). `lean/Round.lean` (kernel, axioms `propext` and `Quot.sound` only): `round_trip`, the simple phase
for every list whose digits after the first are at least 2,

    visit [1, b1+2, ..., bn+2, c+2]  ->  visit [1, 2, b1+2, ..., bn+2, c+1]

in `cost bs c` steps, and `round_cost`: `cost bs c = 12 (b1 + ... + bn + c) + 24 n + 53`, i.e. 12 times the sum of the
digits after the first, plus 29. The five cell rules it composes (`start`, `digitR` B across one digit, `turn` at the
right end, `digitL` D back across one digit, `finish` at the left end) are in `lean/Rules.lean`, written by
`py/gen_rules.py` from symbolic traces; `round_trip` chains them by induction over the list (`sweep_right`,
`sweep_left`) and a tape identity (`back_to_digits`). With c = 0 the trip ends with last digit 1, where a reset
starts; the resets are not proved.

**Computed (trusted).** `tmrun` (C): no halt in the first 29,340,000,000 steps; 299 left-end visits of D, digit
tapes from the second on (`py/digits.py`); the simple-phase rule on 289 of the 297 transitions, the others being the
seven resets above and the first one.

**Lean, the resets** (`lean/Map.lean` to `lean/Run.lean`, kernel, axioms `propext` and `Quot.sound` only):
`resetMap_sound`, the reset map on digit lists; `orbitFrom_sound`, the chain of round trips and resets from the blank
tape; `no_halt_1e95`, no halt in the first 10^95 steps, by kernel evaluation of 101 resets; `no_halt_1e1966` (native),
2,001 resets. See the section below.

**Heuristic.** Resets 8 to 10, the level-up rule, and the reset rule of `py/reset_sim.py`, which follows the orbit
through 2,999 resets without a halt (below).

**Lean, halts-iff** (`lean/Hybrid.lean`, 23 December 2026): `halts_iff_hybrid`, the machine halts from blank tape if
and only if the hybrid run (the proved map, with cell steps where it has no answer) reaches `halt`. No hypothesis.

**Open.** Whether it halts. The Lean reset map covers the cases the orbit has met so far, and some digit lists that
the orbit has not met halt; nothing yet shows that the orbit stays in the covered cases forever.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB/lean/check.sh
python3 holdouts/1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB/py/gen_rules.py | diff - holdouts/1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB/lean/Rules.lean
python3 holdouts/1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB/py/gen_bounce.py | diff - holdouts/1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB/lean/BounceRules.lean
gcc -O2 -o /tmp/tmrun tools/c/tmrun.c
/tmp/tmrun 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB 29340000000 at D L 1000000 | python3 holdouts/1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB/py/digits.py check   # 2 minutes
python3 holdouts/1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB/py/resets.py 300   # resets by rsim (heuristic), 5 minutes
python3 holdouts/1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB/py/reset_sim.py check        # reset rule vs resets 1..10
python3 holdouts/1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB/py/reset_sim.py chain 600    # orbit, 2,999 resets in 10 minutes
python3 holdouts/1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB/py/reset_check.py 1 300 8 5  # vs direct runs, 10 minutes
```

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 1.69x10^15 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 1.13x10^10 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 2,254 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB 400
```

## Further run and the shape of the resets (4 December 2026, stack-ladder worker)

DeepMind's reduction of this machine (`M_1RB0LF_1LC1RF_HHH1LD_0LE0LB_0RA0LA_0RA1RB.lean`) is a run-length
encoding of the tape (runs of 1s separated by single 0s) with one-cell steps between four modes A, B, D, F; it has
no era rules, so the acceleration has to come from the digit phases and the resets.

- `rsim.py` run for 20 minutes: no halt to step 6,202,638,486,147,219 (heuristic: its trip jumps are validated, not
  proved). Near 10^13 the right part of the tape is digit words `0 0 1 1 (0 1 1)^k` again (the left part holds
  34,287 copies of `0 1 0 1^4`); at the end the tape is a row of ternary blocks (below). Whether the seventh reset
  ended was not checked.
- The resets are **ternary odometers** (observed): the tape becomes blocks `0 1 0 1^4 (0 1 1)^n` with
  n = 3^k - 1 (2, 8, 26, 80, 242, 728, 2186, 6560, 19682, 59048, 177146, 531440), and a front moving left merges
  three neighbouring blocks of level k into one of level k+1 (`tmrun ... 4000000000 every 200000000`, compressed).
  Behind the front the low levels stay (99 blocks of level 0, 78 of level 1, 74 of level 2 at step 4*10^9). So
  the reset is a base-3 carry, and its length is exponential in the number of levels: a description of one reset
  as a map on the level counts (with residues of the irregular front block) is the H2-style step that would let a
  simulator jump whole resets.

## Resets 8 to 10, and the level-up rule (7 December 2026)

`py/resets.py` runs `rsim.py` (exact per macro step; its jumps over many identical round trips are validated against
direct simulation, not proved) and stops at every left-end visit of D that it does not jump over. It reproduces the
seven resets above exactly and continues (heuristic):

| reset | steps | before | after |
|---|---|---|---|
| 8 | 47,792,917,980 -> 337,308,925,130 | [1, 2^16030, 4^98, 10^78, 38, 28^73, 82, 528, 730^4, 2200, 23570, 19684^2, 1] | [1, 4^16031, 10^98, 28^78, 112, 82^73, 244, 1582, 2188^4, 187648, 34287] |
| 9 | 470,219,529,852 -> 1,495,263,935,938 | [1, 2^34286, 4^16031, 10^98, 28^78, 112, 82^73, 244, 1582, 2188^4, 187648, 1] | [1, 4^34287, 10^16031, 28^98, 82^78, 334, 244^73, 730, 4744, 6562^4, 273332] |
| 10 | about 4.009·10^12 -> about 1.838·10^15 | (tape of 3.03·10^6 cells) | (tape of 6.76·10^7 cells, not listed) |

No halt. Most digits are 3^k + 1 (2, 4, 10, 28, 82, 244, 730, 2188, 6562, 19684: *level* k). In resets 8 and 9 the
run of c 2s becomes c + 1 4s and every other digit except the last few becomes 3d - 2, i.e. moves up one level
(38 -> 112 -> 334, 528 -> 1582 -> 4744); the last two to five digits are merged into one or two new digits
(`2200, 23570, 19684, 19684, 1 -> 187648, 34287`; `187648, 1 -> 273332`). This fits the ternary picture above: the
blocks `0 1 0 1^4 (0 1 1)^n` with n = 3^k - 1 are the digits of level k on their way up. Earlier resets regroup more
of the list (reset 7: `4^153 -> 10^78`). A description of the merged tail would give a reset-level map, which is
what a decision needs.

DeepMind's cryptids repository has a Lean `HasStackReduction` for this machine (PR 55, compiled here, see the
status page): the tape as runs of 1s separated by single 0s, four modes. It proves that the run stays in that
encoding until a halt, so it decides nothing by itself.

## A reset as a map on digit lists (7 December 2026)

`py/reset_sim.py` describes a reset in words of the tape: z = `0101111` and x = `011`, and a digit d >= 2 is
z x^(d-2) (the leading 1 acts as a digit 2, a bare z). Followed bounce by bounce in direct runs of resets 3 and 5:

- A cursor `0 1` walks left from the right end and eats one word per bounce. It carries a partial p, starting at
  -1: an x adds 3, and a z emits the digit p + 5 and sets p back to -1. So a digit d that is eaten whole comes out
  as 3d - 2, the level-up seen in resets 8 and 9.
- A counter, 2d - 1 for the digit d before the trigger 1, allows that many bounces plus one. When it runs out, the
  cursor parks: a marker stays on the tape with its partial stored next to it. The rightmost digit D emitted in
  that phase becomes the new counter, 2D - 1. The other emitted digits go back on the tape and are eaten (and
  tripled) again by a new cursor.
- A cursor that meets a park eats what was left of the parked digit in one bounce. When it reaches the left end,
  the list is [1] + the emitted digits + [counter + 1].
- Two rarer events show up later in the orbit. A park can meet an older park: then the digit closes, the stretch
  down to the next park is left as it is, and that park carries on (first at reset 21). And three parks can be in a
  row (first at reset 229). Their rules were read off small direct runs.

The rule reproduces resets 1 to 9. Run before reset 10 had been read, it predicted reset 10 exactly: 25 runs of
digits, ending `... 2164912, 4782970, 8076215`. `py/resets.py 1200 1.2e8` (20 minutes) then read the same list off
`rsim.py`, ending at step 1,837,925,077,378,067. Every case the orbit uses was also checked against a plain C
simulator (`py/dsim.c`) by `py/reset_check.py`, on random lists `[1, d2, ..., dk, 1]`:

- 239 of 239 random lists match, and 60 of 60 lists chosen to use the rare cases match.
- The 61 other random lists use cases the rule does not cover (marked untested in the code). For example, a park
  can meet a marker that has nothing left of it, or a phase can emit no digit. Some of these lists **halt**: for
  example `[1, 2, 8, 3, 6, 8, 1]` halts after 284,456 steps, and `[1, 7, 4, 5, 1]` after 59,388. So a halt is
  possible in a reset, at least from lists of this shape.

Followed reset after reset from the blank tape, the rule never meets an untested case in 2,999 resets (10
minutes). The last list has 9,402 runs, and its largest digit has 2,933 decimal digits. Parks meet older parks 358
times, and three parks are in a row 3 times.

This is heuristic. The rule is read off runs and not proved: it is exact on everything it was tested on, but it is
not known to be complete. A decision would need the cases the orbit uses to be proved as tape rules (as
`lean/Round.lean` does for the simple round trip), and an argument that the orbit never reaches a halting case.

## Where a reset can halt (7 December 2026)

`py/halt_check.py lists 8 6` runs one reset directly from each of the 137,256 lists `[1, d2, ..., dk, 1]` with
digits 2 to 8 and up to six digits. Alongside, the reset rule runs until its first uncovered case. 204 lists halt,
and every one of them first has a **bottom park**. In a bottom park, the counter of a phase runs out on exactly
the bounce that eats the leading z, so the cursor parks (as Pm, partial -1) with nothing left of it. In the halts
seen, a later cursor then reaches a park that sits directly on that Pm and eats into it, and the machine reads
`0 B>0`. A bottom park does not always lead to a halt: 4,581 lists have one and do not halt (in that reset).

In the run from the blank tape, the bounces left when the leading z is eaten (the margin; a bottom park needs
exactly 1) equal the last digit of the reset's result plus 1. `py/halt_check.py orbit 60` lists them: 6, 3, 27, 154,
99 for resets 2 to 6, then 16,032, 34,288, 273,333 and 8,076,216 for resets 7 to 10, and above 9·10^7 after that.
About 3 times larger each time. So halting needs one counter, a number with hundreds of decimal digits by then, to
hit an exact value. Heuristically that does not happen, but this is no proof: the margin is fixed by the
arithmetic of the resets, not drawn at random.

## The reset map in Lean, and 10^95 steps (7 December 2026)

`lean/Map.lean` writes the reset rule as a Lean function, `resetMap`, on digit lists kept as runs (value, count),
and proves it sound (`resetMap_sound`): whenever it returns a list, the machine goes from the trigger visit
`[1, ..., 1]` to the left-end visit with that list. Where no lemma applies it returns nothing, so an answer is
never wrong. Everything is checked by Lean's kernel, with the axioms `propext` and `Quot.sound` only. The parts:

- `lean/BounceRules.lean`: 22 tape pieces of a bounce, written by `py/gen_bounce.py` from symbolic traces (the way
  `py/gen_rules.py` writes `Rules.lean`).
- `lean/Bounce.lean`: whole bounces for every word list (the cursor eats an x or a z), by induction over the words.
- `lean/Reset.lean`: the start and the end of a reset, and resets in one phase.
- `lean/Park.lean` and `lean/Steps.lean`: parks (the counter runs out and the rightmost new digit sets the next
  counter), and the cursor meeting an old park P or Pm.
- `lean/PP.lean`: a park meeting an older park. D passes both old cursors, which look to it like x^(r+2), and goes
  on to the next older park, or to a third park right under them, or to the left end.
- `lean/Map.lean`: the tape as tokens (x^n, z, P, Pm, and runs of equal digits), one bounce, runs of x's and of whole
  digits eaten at once, and the whole reset.
- `lean/Orbit.lean`: the round trips between resets (`rounds`, from `round_trip`) and the chain from the blank tape
  (`orbitFrom_sound`; D first stands at the visit `[1, 2, 1]` after 127 steps).
- `lean/Bound.lean` and `lean/Run.lean`: after n steps from the blank tape every cell more than n away from the head
  is blank, so a visit whose last 1 is far to the right takes at least that many steps.

Lean's kernel evaluates the chain through the visit after the 101st reset in about 90 seconds. That tape's last 1
lies about 1.2·10^95 cells right of the head, so **the machine does not halt in its first 10^95 steps**
(`no_halt_1e95`). Compiled evaluation (`native_decide`, which also trusts the compiler) goes on to the visit after
reset 2,001: no halt in the first 10^1966 steps (`no_halt_1e1966`, about 5 minutes; until 27 December it went to reset 1,001 and 10^986
steps). Run in Lean's interpreter (`OrbitProbe.lean`), the map answers every reset through 4,501, where the run was stopped after 28 minutes.

The Lean map and `py/reset_sim.py` agree on every reset of the orbit that the Python rule follows in 4 minutes
(resets 2 to 2,347, compared by a hash of each list every 250 resets; list by list on resets 2 to 300), and on
40,000 random digit lists. Every event the orbit uses is covered: P-on-P from reset 21, resume at P from reset 24,
resume at Pm from reset 123, three parks in a row from reset 229.

The comparison found one ending that the Python rule got wrong. When a P merge eats the leading z, the cursor keeps
its partial p, and D reaches the left end with x^(p+1) in front of the digits: that tape is not in digit form, and
the next round trip turns those x's into a digit p + 3 instead of a 2. The Python rule dropped the x's, and so did
the decoder of `py/reset_check.py`, so the two agreed. Both now mark the case (`end-partial`, untested). The orbit
does not meet it through reset 2,347.

This decides nothing yet. It proves each reset the orbit goes through, one at a time, up to where the evaluation
stops. A decision needs an argument that the orbit stays in the covered cases forever, and so never reaches a
halting list.

## Looking for an invariant (7 December 2026)

To decide the machine with the Lean map, one would need a property of the digit lists that holds after every reset
and keeps each later reset inside the cases the map covers. The search for one found no such property. Here is why.

**The lists.** After reset i the list is mostly long runs of level digits 3^k + 1, with a few other digits between
them. Each reset moves every digit eaten whole from d to 3d - 2, one level up. The last ten or so runs, where the
parks happen, are rearranged each time: run lengths change, and new digits off the ladder appear (`py/reset_sim.py`).

**How close the orbit comes to a halt.** Every halt seen in small lists comes after a bottom park, where a phase's
counter runs out exactly on the bounce that eats the leading z (`halt_check.py lists`). For a phase with counter C,
let u be the number of bounces it would need to reach and eat the leading z. A bottom park is C + 1 = u.
`python3 py/halt_check.py distance 700` computes both numbers for each of the 3,766 phases of resets 2 to 700:

- Both numbers grow about 8-fold per reset. The closest approach is |C + 1 - u| = 10^-3.3 · C, at reset 485. That
  is about what 3,766 independent random tries would give.
- C + 1 - u is evenly spread mod 2, 3, 4, 9 and 27. Counters are always odd (2D - 1), but no parity or other
  congruence keeps C + 1 - u away from 0.

So halting from the blank tape comes down to an exact equation, C + 1 = u, between two numbers that have about
0.9·i decimal digits at reset i. With no congruence ruling it out, the equation looks like a Collatz-type
coincidence, just as in other cryptids. No invariant of the usual kinds (sizes, residues, the shape of the runs)
can exclude it.

**What does hold.** Small changes to the orbit's lists stay covered: 4,240 random changes of one run's digit or
count, in resets 15 to 120, never leave the covered cases. Random tails do not: replacing the last few digits with
random ones gives a phase that emits nothing in 6,477 of 6,540 tries. So the orbit's tail is far from random in one
way: every phase's counter is at least about 1.38 times the bounces it needs to emit its first digit (resets 2 to
150; the ratio reaches 10^0.14 at resets 15 and 52 and goes no lower). That inequality looks like something an
invariant could prove. Even with it, the bottom-park equation above would remain.

## Halts-iff with no hypothesis (23 December 2026)

`lean/Hybrid.lean` (axioms `propext`, `Classical.choice`, `Quot.sound`):

```lean
theorem halts_iff_hybrid : HaltsFromBlank ↔ ∃ k, hrun k ks0 = .halt
```

The machine halts from blank tape if and only if the hybrid run from the first left-end visit `[1, 2, 1]` reaches
`halt`. The hybrid run (`tools/lean/TM/Hybrid.lean`) applies the proved map `orbitStep` (the round trips of the
simple phase, then the reset map) at a left-end visit. Where the reset map has no answer, it writes the tape out,
runs the machine one step at a time, and reads the tape back as a left-end visit as soon as it is one again. So
the cases the reset map does not cover are no longer a hypothesis: they are cell steps of the same run.
`hrun_of_orbit` says that while `orbitStep` answers, the hybrid run is its orbit, so the 101 resets of `lean/Run.lean`
are its first moves.

**How far the map answers (23 December 2026).** `lean --run lean/OrbitProbe.lean N` applies `orbitStep` along the
orbit from the blank tape and stops at the first reset the map has no answer for. A long run of it in Lean's
interpreter (a computation, not a proof; 3 hours, with checkpoints, as the job
`1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB-reset-map-reach` of the project's long-run tool) answered every reset
through number 8,543 and was stopped there because its state had grown to 150 MB (26,496 runs of digits). The
Python rule `py/reset_sim.py` had followed 2,999. So no reset on the orbit is known to be uncovered, and up to there
the hybrid run never needs a cell step. The cases the map does not cover (the `end-partial` ending, bottom parks,
the halting lists of `py/halt_check.py`) have only been seen on digit lists the orbit has not met.

The machine is still open. The theorem moves the halting question to the hybrid run and does not answer it; a halt
can only come from a cell step in a reset the map does not cover.

## Pages

- [`pages/holdouts/1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB/explainer.html`](../../pages/holdouts/1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB/explainer.html)
- [`pages/holdouts/1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB/proof-status.html`](../../pages/holdouts/1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB/proof-status.html)

## For later

- Show that the margin (above) never reaches 1 along the orbit, or find where it does. Step counts for the reset
  map would also give a step bound for the 2,999 resets.
- Show that the orbit stays in the cases `resetMap` covers. The equation C + 1 = u (above) has no visible
  obstruction, so this probably needs a new idea, or the machine is a cryptid. The inequality "every phase emits a
  digit" may be provable on its own.