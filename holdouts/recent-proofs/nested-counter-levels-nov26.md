# Level-by-level invariants for the draining ternary odometer: what the experiment shows (26 November 2026)

Section H of `holdouts/recent-proofs/technique-survey-nov26.md`. Machines:
1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD and 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB. The second is the mirror
image of the first started in another state, so both obey the same local rules; everything below was run on the
mirrored table of the first (`1LB0RD_1LC0LF_1RA1LF_0RA0LE_1RD---_0LA0LD`, sample state D), as `py/cdigits.py` does.

Status: exploratory. Nothing here is a proof. Scripts are in `holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/py/` (`walls.py`, `gen2.py`,
`topwalls.py`) and `holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/c/synth.c`; outputs in `holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/data/`.

## 1. The grammar

At a sample the tape is `TOP digit* (1000)^L 100 head`. A digit is a run of r blocks `1000` and then a wall.

* Counter walls: Z = `101010`, O = `10`, T = `100000`.
* Every other wall of the earlier notes (`b1_2`, `b2_1`, `b1_4`, `b2_3`, `b1_7`, `b3_3`, `b2_5`) is a single block
  `1^a 0^b`, and each one comes from a fusion. When the carry stops on an O whose run is empty, the O cannot give
  up a block, so its 1 is erased and it fuses with the wall above it:
  T+O gives `b1_7`, `b1_2`+O gives `b1_4`, `b2_1`+O gives `b2_3`, `b2_3`+O gives `b2_5`, O+O gives one more run
  block (the two digits disappear, which is the merge 1,931 + 0 + 10,064 = 11,995 seen at 6x10^65), Z+O gives O O.
* The far-end "gadget" is the top wall together with a first digit of run 0. Its cycle of nine is
  `b1_2`, `b2_1 [0]T`, `b1_2 [0]Z`, `b1_2 [0]O`, `b1_4`, `b2_1 [0]Z`, `b2_1 [0]O`, `b2_3`, `b2_1`, and each step is
  one carry out of the first real digit. `b1_4` is the step that turns the last run into a new bottom digit.
* A gadget in the middle is a digit that never passes a carry upward. It cycles
  `[a]b2_3`, `[a-1]O [0]b2_1`, `[a-1]O [0]b1_2`, `[a-1]b2_3`, losing one block per three carries and taking two
  blocks per cycle from the digit below it. Everything above it is frozen until a reaches 0. It is born from
  `[a]T [0]O`. This is the nesting: the tape is a stack of counters, and only the lowest one runs.

`data/wall_table.txt` gives, for every block `1^a 0^b` with a <= 4 and b <= 9, what one carry does to it at the tape end
and after a run (symbolic runs of the machine, `py/walls.py`). The 270 window rules met in the
first 300,000 sweeps (10^11 steps) of the real run all fit the description above. The carry chain is
transparent: the local outcomes are the same with and without a chain of T digits.

## 2. The grammar alone is not a safe closed set

Halting walls exist: a carry into `b2_4`, `b3_4`, `b4_2`, `b4_3`, `b4_4` or `b4_5` halts (`data/wall_table.txt`).
And tapes of the grammar reach them. The smallest example is `[0]b1_2 [2]O [1]O [0]`, cells
`1001000100010100010100`, which halts 5,370 steps after the sample (direct simulation, `c/synth.c`).

The route below was traced in full on four halting tapes. Of 60 random halting tapes, 55 end with its last step
(`b2_2`, then `b2_4`); the other 5 end at `b4_3`, and how they get there was not traced.

1. The top wall is `b1_2` and a middle gadget `[a]b2_3` sits directly below it.
2. The gadget drains to a = 0 while the top is frozen at `b1_2`. `b1_2 [0]b2_3` fuses to the top wall `b3_1`.
3. `b3_1` takes one carry and becomes `b2_2`. If the run of the first digit is 0 at that point, the digit goes
   Z, O and then fuses: `b2_2`+O gives `b2_4`. The next carry into `b2_4` halts, whatever the lower runs are.

If the first digit has two or more blocks when `b3_1` appears, the top goes `b3_1`, `b2_2`, `b2_3` and rejoins
the normal cycle. So halting needs the digit below the gadget to hold exactly one block at the moment the gadget
drains, with the top parked at `b1_2`. That digit loses two blocks per gadget cycle, so the condition is
arithmetic: roughly (its run) - 2a = 1 with the right phases.

Random tapes of the grammar (top state uniform over the nine, four digits, digit j with a run uniform in
0..s*2^j, 3,000 tapes per scale, 3x10^7 steps each, `py/gen2.py` and `c/synth.c`):

| scale s | halting tapes |
|---|---|
| 1 | 29 |
| 3 | 24 |
| 10 | 6 |
| 30 | 1 |

The step cap cuts off late halts at the larger scales, so read this only as: halts exist at every scale and get
rarer as runs grow.

## 3. What this means for section H

An induction on the level can prove the regular part: the closed-form jump (the 3^p - 1 increments that take p
digits from all Z to all T are a translation of the runs) for every p, on top of `sweepZ` and `sweepO` in
`lean/Chain.lean`. That is a clean Lean target and would put the accelerator's first ingredient in the kernel.

It cannot prove non-halting by itself. Any closed set has to exclude step 3 above, and that depends on the exact
values of two runs at a collapse, not on the shape of the tape. In the real runs the top digits hold thousands of
blocks and collapses are separated by enormous times, so a hit is unlikely each time, but that is a probabilistic
argument of the kind made for cryptids, not an invariant. I have not found a structural reason why the real orbit
could never meet the condition.

## 4. The top walls of the real runs (26 November 2026)

`py/topwalls.py` runs the exact accelerator `py/oacc.py` from the first sample after step 10^6 and looks at the
far end after every macro step (25 minutes per machine; outputs `data/c2_topwalls.json`, `data/c1_topwalls.json`).

| machine | reached | top walls seen | `b3_1`, `b2_2` or a halting wall anywhere | `b1_2` with `b2_3` directly below |
|---|---|---|---|---|
| 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD | 5.16x10^86 steps | `b1_2`, `b2_1`, `b1_4`, `b2_3` | never | never |
| 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB | 1.92x10^85 steps | `b1_2`, `b2_1`, `b1_4`, `b2_3`, and `b2_5` four times near 1.2x10^7 | never | never |

So neither run has entered the first step of the halting route. A gadget stood directly below the top wall only
early on: between 1.1x10^6 and 3.2x10^6 steps in the first machine (under `b1_4`, `b1_2` and `b2_1`, in the
safe phases) and near 8x10^6 steps in the second. After that the wall below the top is always a counter digit.
The other odd walls (`b1_7`, `b3_3`, `b2_5`) occur only lower down. Steps before 10^6 are not in this log; the
window rules of the direct run from 2x10^5 steps show no such wall either.

This is an observation up to these step counts, not an invariant.

## 5. The halting condition at the far end, in closed form (2 December 2026)

`py/topcases.py` starts from every far-end configuration with small runs: a top wall (`b1_2`, `b2_1`, `b1_4`,
`b2_3`, and the unusual `b3_1`, `b2_2`, `b2_5`, `b3_3`), optionally a middle gadget with run a <= 3 directly below
it, a first digit `[r]W` with r <= 4, then three digits with 1,000, 3,000 and 9,000 blocks. Each is followed with
exact sweeps (`data/topcases.txt`: 1,560 start tapes, 125 halt). Under the four top walls the real runs use, a
tape halts only when the top wall is `b1_2` and a gadget is directly below it. With no gadget below, none of
those four top walls halts, whatever the first digit holds.

The halting tapes fit one formula. With the gadget directly below `b1_2`, run a, and the digit `[r]W` below it:

    halt  exactly when  r + (1 if W is T, else 0) = 2a + 1 + p,
    p = 0 for [a]b2_3,   p = 2 for [a]O [0]b2_1,   p = 1 for [a]O [0]b1_2.

`py/topformula.py` checks this on 12,960 start tapes (the four top walls, an optional first digit of run 0 above
the gadget, a <= 5, r <= 14, the three walls): 54 halt, and all 12,960 outcomes agree with the formula. A
gadget under `b2_1`, `b1_4` or `b2_3`, or separated from `b1_2` by a digit, never halts in this range.

The left side minus the right side does not change while the gadget drains: the digit loses two blocks per
gadget cycle and the gadget loses one. So the condition can be read off when the gadget is born, long before
the collapse. Together with section 4 this gives the picture: the real runs halt only if a gadget is born
directly under the top wall `b1_2` with the digit below it holding exactly 2a + 1 + p blocks (one fewer if it
is a T). In the logged runs no gadget has stood under `b1_2` in the dangerous forms at all.

Limits: this is tested, not proved; the lower runs were large and all digits below were Z; and a collapse in
which two digits run out at nearly the same time is outside the table.

## 6. The four far-end sweeps of the route, in Lean (2 December 2026)

`lean/Route.lean` in the folder of 1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB (generated by `py/route_lean.py` in
the folder of 1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD, checked by `lean/check.sh`) proves, for every list of
carry digits and all run lengths:

| theorem | sweep |
|---|---|
| `sweepFuse` | top wall `100` with a drained gadget `11000` below it: the carry fuses them into the top wall `1110` |
| `sweepB31` | top wall `1110`: the carry turns it into `1100` |
| `sweepFuseO` | top wall `1100` with an O digit of run 0 below it: the carry fuses them into `110000` |
| `haltB24` | top wall `110000` and every digit below a T digit: the machine halts in this sweep (`Halts`) |

Each is a full sweep from sample to sample, built from one new stop piece and the chain lemmas of `Chain.lean`
through a generic lemma `sweepGen` (any stop pattern). This is the route of section 2, kernel-checked sweep by
sweep. It is not yet the condition of section 5: that also needs the sweeps between these four, in which the
lower digits count, and those need the closed-form jump for every number of digits (next steps 1 and 2).

## 7. The closed-form jump for every number of digits, by induction on the level (2 December 2026)

This is the induction section H asked for, and it goes through. `lean/Jump.lean` in the folder of
1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB (generated by `py/jump_lean.py`) proves `jump`: for every p, p Z digits
next to the head with runs l become p T digits with runs `sh p l`, the last run goes from z to `zs p z`, whatever
stands above them, provided `ok p l` (every O digit has a block to give when the carry stops on it).

The proof is the level recursion itself: a counter of p + 1 digits is three runs of the counter of p digits, with
the carry into the top digit as a Z and then as an O in between (`carryZ`, `carryO`, from `sweepZ`, `sweepO` and
two new sweeps with an empty chain). `sh`, `zs` and `ok` are defined by the same recursion, so no closed formula
is needed in the proof; `sh 3 [100, 100, 100] = [99, 98, 94]` and `zs 3 0 = 35` are checked as examples. The
statement is reachability, without a step count.

This puts the first ingredient of the accelerator `py/oacc.py` in the kernel for all p. Not done: `ok` as an
explicit bound on the runs, the step count, and a jump that starts from any counter value, not only all Z.

## 8. A configuration on the route halts, for every number of lower digits (2 December 2026)

`lean/RouteHalt.lean` (written by hand, same folder) joins sections 6 and 7. `route_halts`: the top wall `100`, a
drained gadget `11000` directly below it, a first digit T with run 0 and p + 1 further T digits whose runs have
enough blocks (`okRoute`): the machine halts, for every p and every last run. This is the case a = 0, r = 0,
W = T of the condition of section 5 with any number of lower digits, checked by the kernel. The proof is one
fusion sweep, the jump of p + 2 digits under the top wall `1110`, the carry to `1100`, two jumps of the lower
digits around the carry that turns the first digit into an O, the fusion into `110000`, a last jump, and the halt.

Two instances are in the file, with one and with three lower digits; the direct simulator halts on both (after
5,261 and 302,893 steps with a last run of 5).

Not done: the other cases of section 5 (a > 0, the three gadget forms, a first digit Z or O), the converse (no
halt when the equation fails), and `okRoute` as an explicit bound.

## 9. A gadget of any run: the cycle, the drain and the halt (3 December 2026)

`lean/Gadget.lean` (generated by `py/gadget_lean.py`) extends section 8 to every gadget run.

* `g1`, `g2`, `g3`: the three sweeps of the gadget cycle, `11000` to `10 110` to `10 100` to `11000` with one
  block fewer, above any tape.
* `gadget_cycle`: one full cycle with the jumps of the digits below in between. The digits below go from D to
  `cyc D` (one block more on the first digit, then three jumps: the first digit loses two blocks net).
* `drain`: a gadget with run g loses all its blocks, by induction on g.
* `gadget_halts`: top wall `100`, the gadget `(1000)^g 11000` directly below it, p + 2 T digits D below the
  gadget; if after g cycles the first digit has run 0 (`cycI` computes this) and the runs are large enough, the
  machine halts, for every last run.

The instance in the file is g = 2 with digits of 4 and 60 blocks, which is 4 + 1 = 2 * 2 + 1 in the formula of
section 5. The direct simulator halts on it after 55,017 steps (last run 5), and with 3 or 5 blocks in place of
4 it does not halt in 3 * 10^7 steps.

Not done: the forms `10 110` and `10 100` as starting points and a first digit Z or O (each is a few sweeps
before a state covered here), the hypothesis on `cycI` as the plain equation r = 2g for a first digit T, the
converse, and explicit bounds for the `ok` hypotheses.

## 10. Suggested next steps

1. Finish the condition of section 5 in Lean: the other two gadget forms as starting points, the plain
   equation in place of `cycI`, and the converse (no halt when the equation fails). This turns "does it halt" into a question about the run arithmetic at
   collapses.
2. Look for structure in the bottom of the tape: the small constant runs 63, 65, 67, 71 next to `b2_3` recur
   across many decades of `data/c2_oacc_decades.txt`, which suggests the generator of new digits is regular even
   if the top collapses are not.
