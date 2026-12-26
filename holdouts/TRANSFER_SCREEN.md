# Which other machines could be decided the way the word-queue machine was?

`1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE` was shown to halt by running its exact map until it stopped, in the phase after
phase 3,249,997, about 10^791,000 steps in. This note asks which of the 465 machines on the official list could fall to the same
method. **None was found.** Everything here is measured, not proved.

## What made it work

1. The exact map has a cost per phase that grows slowly, while the step count grows by a fixed factor per phase. Millions of
   phases are affordable, and each buys a fraction of a decade.
2. **The tape has a young end.** Small numbers are born there for ever at a steady rate, and what happens to them depends on
   remainders of the big ones. So the chance of a halt per phase does not fall as the tape grows. It was about 1 in 2.5 million
   phases, about 1.7*10^-6 per decade of steps.
3. That chance is large enough: a few million phases, not 10^38.

Point 2 is the rare one. In most of the undecided machines with a known map, a halt needs an exact coincidence with a number the
size of the tape (a power of two, a block of length 1 or 2). That chance shrinks as the tape grows and the total stays tiny.

## The screen

`tools/c/late_halts.cpp` takes tapes from a machine's own run, draws the big counts again at random, runs each on to 10^65 steps
and counts halts that come more than 4 decades later. A machine like the solved one keeps halting at a steady rate.

| | machines |
|---|---:|
| on the official list | 465 |
| too slow for the accelerator (nothing measured) | 379 |
| measured, about 40 s each on one core (7.8*10^7 decades together) | 86 |
| with late halts | 10 |

The late halts belong to machines whose halts are understood already. One is the decided
`1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF`. Four halt with a fixed chance at rare events (`coin` in their status files), and the
next event of the true run is out of reach. Five need a walk to reach its edge or an exact power of two, with recorded odds of 10^-10 or
less. None is a new candidate.

**What the screen cannot say.** It is not sensitive enough to rule out the solved machine's own rate: run on that machine for 60 s
it saw 0 late halts in 211,000 decades, where 0.35 are expected. Of the 76 machines without a late halt, 10 were followed for the
1.8 million decades that would make such a rate unlikely (5%); 54 were followed for 100,000 decades or more, which excludes rates
above about 3*10^-5. So the candidates below were chosen by their maps as well.

## The four best candidates, 25 minutes each

| machine | decades | late halts | rate per decade (95%) |
|---|---:|---:|---|
| `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA` | 12,300,000 | 0 | below 2.5*10^-7 |
| `1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB` | 1,730,000 | 0 | below 1.8*10^-6 |
| `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE` | 197,000 | 0 | below 1.6*10^-5 |
| `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA` | 194,000 | 0 | below 1.6*10^-5 |

- **The last two were the best match left**, since their tapes keep making new small patterns at a steady rate, as the solved machine's do.
  An exact simulator made for them (`1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE/c/trips.cpp`), about ten times as fast, then ran 3.7 million decades for each: 0 late halts, below
  4*10^-7 per decade for the two together. That is well below the solved machine's rate, so they are ruled out for a hunt too.
- The first is ruled out at the solved machine's rate.
- The second and its sibling `1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB` (the quarter-splitting pair) were taken further.

## The quarter-splitting pair

A halt needs one of the numbers it makes in a round to be tiny while everything else is huge. That does not happen at a steady rate:

- every start number from 6 to 32,000,005, behind 8 right-hand sides, 3 rounds each: 256 million starts, none stops;
- for 30 million random starts near 2^49 the smallest number left in a round is below start/2^k with a chance that falls by about 5 for
  each step of k (0.44 for k = 1, 5*10^-4 for k = 5, 7*10^-8 for k = 10), so roughly like (ratio)^-2.3.

If that power law goes on, a halt after the 10^1,000,003 steps already run has a chance far below 10^-100,000. The numbers are from
the first table, `1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB`; the sibling has rules of the same shape with its own constants and is
only expected to behave alike. So the pair needs a proof, not a hunt. A finite list of bad tapes closed under predecessors was tried
and does not close: allowing any right-hand side makes the list grow without end.

## Reproduce

```sh
cd tools/c && g++ -O2 -std=c++17 -o late_halts late_halts.cpp
./late_halts 1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC 40     # a machine with late halts
cd ../../holdouts/1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB
g++ -O2 -o foldrounds c/foldrounds.cpp && ./foldrounds all 6 1000006 3 && ./foldrounds tail 3000000 5
cd py && python3 check_foldrounds.py ../foldrounds            # against py/evmap.py
```
