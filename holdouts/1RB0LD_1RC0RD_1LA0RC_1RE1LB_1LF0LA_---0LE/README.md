# 1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 64598, a six-state holdout of group G05 (growth class sqrt/fixed: the left side grows). **Never halts** (outside proof).
Each lap copies the tape 5 cells further left; all change happens in an irregular zone of about 900 cells at the
right end, where the lap turns.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LD |
| B | 1RC | 0RD |
| C | 1LA | 0RC |
| D | 1RE | 1LB |
| E | 1LF | 0LA |
| F | --- | 0LE |

## Decided outside: it never halts (28 December 2026)

SerbianKnifeFight proved in Coq that this machine never halts: [busycoq pull request 168](https://github.com/ccz181078/busycoq/pull/168), merged into the BB6 branch (`976a349`).
The maintainer then replaced it by a shorter proof of the same cycle, `verify/Bouncer64598.v` (`1e7c63b`).

- **How it goes.** Each lap copies the tape five cells further left, unchanged, and all change happens in a small zone at the right end. From about lap 4,014,000 on, the zone comes back to the same picture every 3,263,202 laps, whatever stands far to its left and right. So the run repeats for ever. Coq checks the start and one whole period by computation.
- **Checked here.** With Coq 8.20.1 on busycoq `88c1f48` both versions compile and use no axioms: the submitted `ShiftLoop.v` and `ShiftLoop_64598.v` (629 s) and the merged
  `Bouncer64598.v` (1,448 s). The transition table in each is this machine's.
- **Not checked.** `coqchk` was not run, and the proofs were not read line by line.

The rest of this file is this repository's own work, written while the question was open.

## Status

Never halts (outside proof, section above). Our own part: Lean, kernel (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps; in
10,000,000 by `native_decide`. Lean, kernel, for every length and every surrounding tape:
- `lean/Passes.lean`: the shift rules `sweep_right` and `sweep_left_A`;
- `lean/RightPass.lean`: the right sweep as a 4-state transducer on tokens (`rule_sound`, ten crossings), and
  `pass_sound`, the sweep over any token list the transducer accepts, by induction on the list;
- `lean/LeftPass.lean`: the left sweep's crossings of a block `1^(2k) 0` from two of its three states, for every k,
  with the next state given by k mod 3.

C (`tools/c/triage.c`): no halt in 10^9 steps; `c/laps.c`: none in 2·10^9.

**The 115-119 wall-carry signature is an artefact here** (25-26 November 2026). The screen in
`holdouts/recent-proofs/recursive-sweeps-nov23-25.md` flagged this machine because, near the left end, the first
segment entry takes the values {2, 5, 8} (or {0, 3, 6}, {1, 4, 7}) behind the fixed word `7 7 1 1 2`. Each value
occurs exactly once per lap (2,910 times each in 3·10^7 steps), because each lap copies the whole tape left of the
turning point unchanged (below). The values are the steps of one leftward zigzag through a `1^8` block, 3 cells at a
time. They are not a carry coming back from the far end. The busycoq #115 proof does not transfer as it stands.

## What it does

All of this is measured on the run (`c/`), except where a Lean file is named.

- **Laps.** A lap runs from the left end to a turning point inside the tape and back. The left end moves 5 cells
  left per lap. The turning point does not follow it: in absolute position it stays between -659 and +228 (2·10^9
  steps, 8,281 laps), so laps get longer and the left side grows like the square root of the step count.
- **Each lap copies the tape.** Read from its own left end, the tape after a lap equals the tape before it except
  within the last 5 to 469 cells before the turning point (median 32, over 2,614 laps to 2·10^8 steps,
  `c/copycheck.c`). So everything left of the turning point is an inert record (the *body*), moved 5 cells left
  per lap, and all the change happens in a zone at the right end, fixed in absolute position.
- **Tokens.** At the start of a lap the tape is a word over `x = 1 0`, `y = 1 1 0`, `u = 1 0 0`, `v = 1 1 0 0`.
- **Right sweep** (`lean/RightPass.lean`). Going right, the head crosses one token at a time. Between tokens it is
  in one of four scanner states, a machine state with a fixed word on its left: `D0` (D, `1 0 1 0`), `D1` (D,
  `1 1 1 0`), `E` (E, `1 0 1 0 1`), `C` (C, `1 1 1 0`). From D, `x` and `y` keep D and `v` gives E; from E, `x` keeps
  E and `y` gives `D1`; from C, `x` gives `D0` and `u` gives E. Behind it the head leaves blocks `1^(2k) 0`
  (k = 1 to 6 in the run). The run never shows D on `u`, E on `v`, or C on `y` or `v`.
- **Left sweep** (`lean/LeftPass.lean`). Going left, the head reads the blocks back and writes tokens again. It has
  three states, `L0` (D), `L1` (A), `L2` (B), standing on the `0` at a block's end. From `L0` a block `1^(2k)` gives
  `L0`, `L1`, `L2` for k = 1, 2, 3 (mod 3); from `L2` it gives `L2`, `L0`, `L1`. `L1` first makes a short trip of
  11 cells right over the tokens it has just written, so its crossings depend on them.
- **The turn: E on `u`.** When the right sweep, in E, meets `u`, the head turns left into the blocks it has just
  written. This excursion either comes back right past the `u` and the sweep goes on in state C, or runs all the way
  to the left end and ends the lap. In 3·10^8 steps: 1,913 excursions came back, after going 10 to 200 cells left
  (most 10 to 20; `c/excursions.c`), and 3,097 ended the lap. Which one happens is not decided by the tokens to the
  right of the `u`; it depends on the blocks to its left.
- **The zone.** Between the turning point and the right end (absolute -659 to +228 after 2·10^9 steps) the tokens
  look irregular, with runs of up to about 15 `u` in a row. The right end set records at laps 346,
  521, 622, 1,145, 1,736 and 2,578 (cell 228) and none in the 5,700 laps after that; the zone grows at its left edge
  instead (the shallowest turning point went from about -220 at 2·10^7 steps to -659 at 2·10^9).
- **Where it can halt.** F reading 0. F is entered only from E reading 0, and E from D reading 0 or F reading 1, so
  going left E and F alternate across `0 1` pairs, and a halt needs that zigzag to meet two 0s in the wrong phase.
  The blocks `1^(2k) 0` (k ≥ 1) have single 0s, and every crossing in `lean/RightPass.lean` and
  `lean/LeftPass.lean` is a run without a halt, so the risk sits in the zone and in the excursions.

## Why the busycoq #115 method does not fit as it stands

In PRs 115 to 119 each sweep runs over the whole list and brings back a carry with three values, and an invariant on
the front of the list closes. Here the sweeps are transducers too, and the left sweep does count mod 3, but the
recursion sits elsewhere: the turning point is wherever an `E`-`u` excursion fails to come back, and excursions nest
inside the right sweep at varying depths. A proof along these lines needs (1) the excursion as a third transducer,
(2) a description of which token words the zone can hold, closed under one lap, and (3) the right sweep and the
left sweep over the body chained into the copy. (3) is within reach with the Lean files here; (2) is the hard part,
and the zone looks irregular, the tracker's "chaotic edge".

## For later

- The `L1` crossing with its 11-cell trip as a rule on tokens, then the left sweep over the body as a list theorem
  like `pass_sound`, and the body copy (3) as a theorem.
- The `E`-`u` excursion as a transducer: find the states the left-moving head can be in during an excursion and the
  condition that sends it back right.
- With both, the lap is a map on token words; then look for the language of the zone (or a potential) on that map.

## First look

Growth class **fixed/sqrt** (left: sqrt, exponent 0.499; right: fixed,
exponent 0.048). After 1,000,000,000 steps: 29,507 cells visited (21,488 left of the
start, 228 right), 17,521 ones.

- left, step 972,854,861: `B>0 1 0^3 1 0^2 1 0^2 1 0^2 1 0 1^2 0 1^2 0^2 1 0 1^2 0 1^2 0^2 1 0 1^2 0 1^2 0^2 1 0 1^2 0 1^2 0^2 1 0 1^2 0 1^2 0^2 1 0 1^2 0 1^2 0 1^2 0 1^2 0 1 0 1^2 0^2 1 0 1^2 0 1^2 0^2 1 0 1^2 0 1^2 0 1^2 0 1^2 0 1 0 1^2 0^2 1 0 1^2 0 1^2 0^2 1 0 1^2 0 1^2 0 1^2 0 1^2 0 1 0 1^2 0 1^2 0 1^2 0 1 0 1^2 0^2 1 0 `
- left, step 988,763,938: `B>0 1 0^3 1 0^2 1 0^2 1 0^2 1 0 1^2 0 1^2 0^2 1 0 1^2 0 1^2 0^2 1 0 1^2 0 1^2 0^2 1 0 1^2 0 1^2 0^2 1 0 1^2 0 1^2 0^2 1 0 1^2 0 1^2 0 1^2 0 1^2 0 1 0 1^2 0^2 1 0 1^2 0 1^2 0^2 1 0 1^2 0 1^2 0 1^2 0 1^2 0 1 0 1^2 0^2 1 0 1^2 0 1^2 0^2 1 0 1^2 0 1^2 0 1^2 0 1^2 0 1 0 1^2 0 1^2 0 1^2 0 1 0 1^2 0^2 1 0 `

## No halt in the first 10^15 steps (27 December 2026)

Every lap copies the tape left of the turning point five cells further left (above). `tools/lean/TM/RightMemo.lean` uses this: a cell list for the left part of the tape, with a proved note on
a suffix once a trip has gone through it (what a head that enters it does, for any tape on the other side). Every
later trip crosses the suffix in one move, so the cost of a trip is only what really changes near the turn.
5.6 billion moves then make 10^15 steps. Lean (`native_decide`, compiled): `no_halt_far` in `lean/FarRun.lean`,
from `lean/MemoRun.lean`; the bound was 10^10. A bound, not a step towards a proof.

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE/lean/check_far.sh     # about 12 minutes, 3.3 GB
```

## Pages

- [`pages/holdouts/1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE/explainer.html`](../../pages/holdouts/1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE/explainer.html)
- [`pages/holdouts/1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE/proof-status.html`](../../pages/holdouts/1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE/lean/check.sh
```

## Where it can halt (24 December 2026)

`lean/Untouched.lean` (kernel, written by `tools/haltside/lean_cert.py`): `halt_untouched`, if the run from blank tape halts, the
head is then on a cell it has never visited, with untouched tape all the way to the left. How often the head reaches that end is in
[HALT_SIDE.md](../HALT_SIDE.md).


## The left end decides (26 December 2026)

A halt can only happen at the left end of the tape (`halt_untouched` above), so what the head meets there is the whole
question.

- **Every lap meets the left end the same way (computed).** From step 1,614 to 2&middot;10<sup>9</sup>, all 8,280
  arrivals at a new leftmost cell are B stepping onto blank tape with `1 0 0 0 1 0 0 1 0 0` on its right (60 cells
  checked to 10<sup>9</sup>: identical too). This is the copying of the tape seen from the left: the left sweep always
  reaches the end in its state `L2` (B). The only other arrival is the first one, at step 664 (A).
- **That turn is safe (Lean, kernel, `lean/LeftEnd.lean`).** `left_turn`: from `0^inf B> 0 1 0 0 0 1 0 0 1 0 0` and
  any tape to the right, 137 steps go 4 cells further left and leave rightward in C,
  `0^inf 1 1 1 0 1 1 0 1 1 0 1 1 1 1 0 C>`, without halting and without reading past the word. So, with
  `halt_untouched`: **if the machine halts, some arrival at a new leftmost cell is not of this form.**
- **One phase off it halts at once (Lean, kernel).** The same left end met by D (`L0`) reaches F on a 0, the halting
  configuration, in 7 steps (`left_halt_D`); met by A (`L1`), in 8 (`left_halt_A`).

So the machine survives because the left sweep arrives at the left end in the same one of its three phases every lap.
The left sweep counts blocks `1^(2k) 0` mod 3 (`lean/LeftPass.lean`) and the body it crosses is the same every lap,
so this is a mod-3 invariant of what the zone at the right end hands over each lap. Proving it was our open step: a
conserved residue of the zone's token word under one lap, or the body copy (point 3 above) together with the phase
in which the left sweep leaves the zone. (`py/left_end.py` writes the Lean file; the arrival count is from a direct
C simulation.)

**There is no count by 3 to conserve; the left sweep synchronises (computed, 26 December 2026).** A search for a
conserved residue found none: over the 3,200 laps to 3&middot;10<sup>8</sup> steps no combination mod 3 of the left end's
position and the numbers of tokens `x`, `y`, `u`, `v` starting at each position mod 3 stays fixed, and neither the
lap's rightmost point nor the start of the excursion that ends the lap has a fixed position mod 3 relative to the left
end (each residue about a third of the time). Instead the phase is forced locally:

- the lap's last leftward pass over the cell 200 cells right of the old left end is, in 5,810 of 5,840 laps to
  10<sup>9</sup> steps (all but early ones), F reading 1 with the same 220 cells around it, and from there it reaches the
  left end in B with `1 0 0 0 1 0 0 1 0 0` on its right (the start of `left_turn`) in 1,101 steps **without reading
  any cell right of where it started** (30 and 100 cells in: 89 and 437 steps, the same);
- putting the head, in a real lap, 30 to 1,000 cells from the left end in each of A, B and D on the block end where
  the left sweep stands, it reaches the left end in B every time (about 1,800 laps per distance to 10<sup>8</sup> steps).

So the three phases merge on the left part of the tape (the left sweep is not a pure count mod 3: `L1`'s short trips
right break it), and what has to be proved is that the left part of the tape has the same form every lap, which is the
body copy (point 3 above), not a statement about the zone.
