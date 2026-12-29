# Very long cycles at the end of a growing tape (28 December 2026)

1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC looked random for ten million rounds and then turned out to repeat every
13,969,659 rounds (found by BGGBacioiuC). The reason is general. If each round reads only near the end of a growing word,
there are moments after which only the last few cells are ever read again. If the same cells stand there at two such
moments, the run repeats. Counters next to the word do not matter as long as they only have to stay large.
`longcycle.c` looks for this on any machine. It treats both sides of the head alike.

```sh
gcc -O3 -march=native -o /tmp/longcycle tools/longcycle/longcycle.c
/tmp/longcycle 1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC 8 900     # finds the repeat by itself, about 6 minutes
```
(With blocks of 8 cells it sees two periods as one: 8,133,112 block words are gained instead of 4,066,556.)

## Result: no new repeat

- All 436 open machines, block lengths 8, 10, 12 and 14 for 2 s each, then the length that got furthest for 20 s:
  **no repeat** (`results-20s.txt`; median 1.5*10^15 steps, least 1.4*10^10). This does not exclude later or longer ones.
- **Six machines have the trait** (irregular word that grows, read only near its end):
  1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD and its mirror sibling 1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB,
  1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC, 1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD,
  1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF, 1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA.
- About a dozen more read only near the end for long stretches, but they are lists of blocks whose exact lengths decide
  what happens and are used up in turn. For them equal tape ends do not mean equal futures.

## How long a cycle to expect

Two moments must agree on every cell that is read later. For random-looking words the chance falls by a fixed factor a
cell, so the wait grows exponentially with the depth that is still to be read. For the two W machines
(1RB1RA_0LC0RF_... and its sibling) no moment in 2*10^7 visits had fewer than 222 cells still to be read, at about 0.38
bits a cell: about 10^14 visits or more. For the next three in the list the same estimate gives 10^30 or more; for
1RB1LA_1RC1RD_... it was not made.

**This estimate was wrong for the W machines** (added 29 December 2026). BGGBacioiuC's bb-return-decider
(https://github.com/BGGBacioiuC/bb-return-decider, `examples/returns/231.loop` and `254.loop`) reports a return for both
at event 6,124,339,200, only 108 events (50 visits) long, needing 124 cells of W. The estimate treats W as random; a short
period of low information can appear far earlier. Checked here with a separate step simulator: from the published
frame, every tested run of ones (5 to 59, 100, 257 and 500) returns to the same frame 25 cells on with 25 more ones,
reading no cell of W beyond those 124. That the blank tape reaches the frame was not checked here.

So the figures above are no reason to skip a longer run on the other machines. For the solved machine the estimate was
20 to 1,000 times too high as well. `wfast.cpp` follows W with the run of ones taken as endless (same W as plain
simulation at visit 3,000,000); it found no repeat in 6.8*10^8 visits, 25 minutes, and was stopped too early.
