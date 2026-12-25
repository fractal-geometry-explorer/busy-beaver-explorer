# One accelerated model for three machines with one table

`1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE`, `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` and
`1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` have the same transition table up to the names of the states. They differ
only in the state they start in. `trio.cpp` is one simulator for all three; a machine is one line in it (start state,
where to cut the tape, when to read the tape in).

It is an exact simulator, not a reduced game: it keeps the whole tape and the exact number of steps. The leaps are
checked by comparison with the machine and argued below; nothing here is proved in Lean.

## Result (25 December 2026)

No halt.

| machine | run to width | steps | earlier here | DeepMind states |
|---|---|---|---|---|
| `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` | 3,962 (25 minutes) | 10^2,383 | round 8,899 of `c/game.cpp`: width 8,906, about 10^5,360 | 10^980 |
| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | 6,000 | 10^3,612 | width 1,688, about 10^1,016 | 10^872 |
| `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` | 6,000 | 10^3,611 | width 2,359, about 10^1,420 | 10^533 |

Some lines of the logs are in `runs.txt`. The table in `holdouts/OUTSIDE_USAGE.md` gave 10^12.7, 10^13.7 and 10^17 as our
depths; it does not see the runs of the reduced models. So the first machine had already been played further than here; what
is new for it is a run of the whole tape with exact steps, which confirms the reduced game up to width 3,962. (Its page
says "more than 10^2,680"; the exact step counts here grow by a factor 4 per width, which makes round 8,899 about
10^5,360.)

A deeper run of the same kind should bring nothing new for a long time: the form of the tape changes when the base-3
digits fill the long block, near width 2·10^15, 2.4·10^74 and 6.45·10^10.

## The model

Cut the tape at the seam (cell 1, 4 or 6 right of the start cell).

- **Left of the seam: a binary counter**, the same one for all three machines. The head always enters it in B or D (names
  of the third machine) and comes back in A for 3·2^w visits, then in E for 3·2^w visits, then the width w grows by one. Its
  steps have a closed form, so it is never simulated.
- **Right of the seam**: cells, runs of a 4-cell word, and base-3 numbers in two alphabets (`1001 1000 1011` and
  `0110 0010 1110`, lowest digit first). Entering a number in E (first alphabet) or A (second) adds 1. The program checks
  the finitely many cases of this rule in the table when it starts.
- **Leaps.** When the same written form comes back three times and only run lengths and numbers have changed, by the
  same amounts, the stretch is applied n times at once. This is allowed only if every number that changed was used by
  nothing but "add 1", and every run that changed is longer than what the stretch takes from it. A second level compares
  only moments at which a full number was just read, which leaps over whole fillings of a block.

The steps of a leap are summed exactly: a run costs linearly in its length, a number by the count of its carries.

## What the three tapes look like

First width at which each form is seen, at the end of an E stretch (R: a long run; numbers: cells between runs):

| machine | forms |
|---|---|
| `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` | one block of 32 words; from width 54 a second block of 1,334,399,889,591,204 words; the small counter behind it loses a digit at 116 and 247 |
| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | one block of 150 words, small counter shorter at 14 and 41; from 246 a second block of about 1.5·10^74 words, its counter shorter at 325 and 756 |
| `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` | one block that grows until width 36, then stays at 40,722,649,898 words; the counter at the far end shorter at 74 and 317 |

These agree with what the three separate models had found (`c/game.cpp` of the first machine counts rounds, round j is
width j + 7; `py/counter/hybrid3.py` of the second; `py/rlmodel.py` of the third).

## What happens when a block fills up: an experiment

`cut` shortens the long block and runs on, so that it fills up at a width we can reach. These are not the real runs.

- `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE`: lengths 33 to 98. 58 of the 66 runs got past the width at which both blocks
  can be full. In 40 of the 66 a further long block formed. No halt.
- `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC`: 18 lengths from 24 to 92, all past the filling. No halt.
- `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD`: 14 lengths from 160 to 290, no halt, but these stopped before both blocks can
  be full.

Table: `cuts.txt`. Most of these runs ended at a time limit of 25 or 55 seconds. This is weak evidence that filling
a block does not halt the machine by itself. It is no more than that: about 4 in 10 random tapes made of the same words halt
(`trio test`), and the real block lengths are other numbers.

## Checks

- **Against the machine, on the real tapes**: whole tape and step count equal at all 35 flips of the counter up to width 17
  (`trio MACHINE 17 check`, to 2.3·10^10 steps on the third machine).
- **Against the older exact run of the third machine** (`c/odo.c`): the 16 flip steps in its table, up to
  101,213,336,369,863,186, are the same numbers.
- **Against the machine, on random tapes** (`trio test`): 6,200 small tapes, 45,191 flips with the whole tape and
  the step count equal, and 2,485 halts at the same step. No disagreement.
- **The second kind of leap** needs longer runs than the machine can make. `trio nested` runs tapes with and without it:
  steps and tapes agree at 245 flips, with 41 such leaps.

## Use

```sh
g++ -O2 -o trio trio.cpp -lgmpxx -lgmp            # needs GMP (libgmp-dev)
./trio 1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD 500    # 1 to 2 minutes; or 1, 2, 3 for the machine
./trio 3 16 check                                 # with the machine beside it
./trio 1 160 cut 57 60                            # second block cut to 60 words at width 57
./trio test 400 1 5000000                         # random tapes: number, seed, steps
./trio nested 4 1 24                              # number, seed, width
```

The cost per width is a few hundred to a few thousand simulated visits, up to 50,000 on the first machine, where the small
counters have a long common period.
