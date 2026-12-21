# Item 10: the runner-and-wall resonance as an exact emission map

Thread "Map the runner-and-wall resonance exactly", 8 December 2026. Machines (one table, three starts):
1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE (start A), 1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC (start F),
1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB--- (start D, mirrored). Everything below is in the table of the first machine.

## Coordinates

At an emission sweep start the tape is `4 2 | frozen row`. Measure cells from the first cell of the gadget (cell 0);
the new runner `110` starts at cell 5. For a wall define its **drift position** P:
P = s for a 1-wall `10` at cell s, P = s + 2 for a 5-wall `111110` at cell s. A wall that is active (left of the moving
runner) keeps P falling by exactly 2 cells per cycle and flips its form every cycle (1 at s -> 5 at s-4 -> 1 at s-4 ...).
Blocks 7 and 9 are two and three 5-walls overlapping (P = s+2, s+4 [, s+6]); a 0 / 4 / 6 block at cell c is a runner
fused with a 1-wall / 5-wall / both walls of a 7, the wall starting at c-1.

## The rules (cycle t counted from the emission, t = 0 at the sweep start)

1. **Runner.** The moving runner starts at x0 (cell) at time t0 and is at x(t) = x0 + 4(t - t0) + shift, where shift
   grows by 2(2f - 1) each time it leaves a wall of form f (f = 1 for a 5-wall): -2 for a 1-wall, +2 for a 5-wall.
2. **Crossing.** If at time t the runner is adjacent to a wall (x + 3 = s), at t + 1 it is fused with it (block 0 or 4),
   and the wall is active from t_a = t + 1 with P(t_a) = P0 + 1, then P(t) = P(t_a) - 2(t - t_a), form f(t) = f0 + (t - t_a) mod 2.
   If the runner, on leaving, overlaps the next wall (touching walls), it is fused with that one in the same cycle;
   both walls of a 7 are fused at once.
3. **Merge.** Runner adjacent to a resting runner at cell s: at t + 1 a 1-wall at s + 1 (P = s + 1) is active from
   t_m = t + 1; then **promotion** at t_m: the frozen walls up to the next resting runner become active with
   P(t_m) = P0, and that runner moves from t_m (x0 = its cell). A resting fused 0/4 at cell c is promoted as a runner
   fused with its wall (x0 = c, the wall active from t_m with P0 + 1).
4. **Emission.** The first active wall reaches the gadget and the next runner is emitted at T = t_a + (P(t_a) + 3)/2
   cycles (the wall's P would be -3 then). The row freezes as it is after T - 1 cycles (the last cycle only rewrites the
   gadget), and every cell moves +1 (the tape grew by one cell on the left).
5. **Contacts.** Every other meeting (the runner reaching a fused runner `2 0`, `2 4`, touching runners `2 2 ...`,
   a wall touching a runner) is a finite local event: `ev2.py` runs it once on the machine (`oracle`, memoised) and
   turns the result back into active walls with their (P, t_a, f), a runner, or a promotion.

**Plain rows in closed form** (only walls between the new runner and the stopping point): with the first wall's
P1, f1 and t_j = (s_j - 4 - 2 sigma_j)/4 the cycle at which wall j fuses (sigma_j = sum over earlier walls of 2f - 1):

    T = t_1 + (P1 + 4)/2,      P'_j = P_j - P1 + 2 (t_j - t_1) = (3/2)(P_j - P1) - (f_j - f1) - sigma_j   (crossed walls, t_j <= T-1)
    uncrossed particles: P' = P + 1;   the old runner freezes at x(T-1) + 1 (fused if it is inside a wall then).

So a crossed wall refreezes at **3/2 of its cell distance from the absorbed wall**, minus a +-1 per wall form passed.
The runner stops about 3 times as far out as the absorbed wall (4T ~ 3 P1).

## Checks (computed)

`evchk2.py ROWS` applies the map to every emission of a dump (`dumpf.c START STEPS`) and compares with the next one;
`evchk3.py` the same on sampled pairs (`dumps.c START STEPS EVERY`).

| run | steps | emission pairs | map exact | mismatches | not covered |
|---|---|---|---|---|---|
| start A | 3e8, every emission | 4,072 | 3,618 (89%) | 0 | 454 |
| start F | 3e8, every emission | 3,346 | 2,988 (89%) | 0 | 358 |
| start D | 3e8, every emission | 3,630 | 3,250 (90%) | 0 | 380 |
| start A | 1e10, every 40th | 541 | 513 (95%) | 0 | 28 |
| start F | 1e10, every 40th | 603 | 564 (94%) | 0 | 39 |
| start D | 1e10, every 40th | 428 | 408 (95%) | 0 | 20 |

Not yet covered (flagged, never guessed): a second active wall reaching the gadget within 7 cells of the first
(`gadget_double`: the emission is delayed by 2, 4 or 5 cycles), the runner reaching the right end with no resting
runner left (`no_particle_ahead`), and a handful of rare contacts. The particle model `particle-model/pmc.cpp`
covers all of these by running the machine locally, so the deep runs use it.

## Deep runs (longrun)

Jobs `<machine>-particle-model-1e17` continue the three 1e15 particle-model runs to 1e17 steps with near-miss
counters (source: `pmc-nearmiss-src/`): at every emission, the deepest stage of the halting chain present in the first
64 tokens (frozen `2 0`, `1 0`, `0 0`), counted when it first appears, logged with the row (`nearmiss.txt` in the
checkpoint). Check run to 1e11 from blank: stage `2 0` appears 5 / 18 / 8 times (A / F / D), `1 0` never.

## Faster model: frozen rows kept whole (8 December, afternoon)

Profiling the deep runs at 2e15 steps showed the tape is almost all right-end crystal (`1551.`: about 1.4 million walls,
28 million cells) and every one of those walls is in the moving frame. At each emission `pmc.cpp` flushed the whole moving
deque back to tokens, and a few hundred cycles later, when the new runner merged and promoted the row, rebuilt it entry by
entry: two O(1.4 million) passes per emission, which was most of the run time.

`pmc-frozen-src/pmc.cpp` keeps a flushed deque of 4096 or more entries whole, as one sentinel token in the pending list with
the parity of its current forms. When the head passes it again, it is adopted whole as the new deque (the cost of passing
it is the deque's stored cost sum), and the few entries in front of it are pushed onto its front. Anywhere the code needs real
tokens (the gadget window, a runner crossing the first frozen wall), entries are peeled off its front one at a time, or the
whole row is expanded as before.

Check: started from the production jobs' checkpoints at 2.06e15 / 2.63e15 / 3.95e15 steps (starts A / F / D), it reaches
each job's own later checkpoint (2.10e15 / 2.79e15 / 4.09e15) with the same token list, step count, cycle count,
emission count and near-miss counters. It runs about 8 to 10 times faster there (4 to 40 times on 1e12-step tests). The
three jobs switched to it at 14:45 UTC with the target lowered to 1e16.

## Results to 10^16 (8 December, 16:35 UTC)

All three runs reached 10^16 steps with no halt and `n000inside` 0. Between 10^15 and 10^16 the stage `2 0` first appeared
11 / 11 / 13 times (A / F / D) and `1 0`, `0 0` never. At 10^16: 59.1M / 43.6M / 58.8M cells, 10.2M / 4.0M / 8.0M walls,
38.6M / 35.5M / 42.7M emissions. The event logs are in each job's last checkpoint (`nearmiss.txt`). Patch queued:
merge-train/incoming/runner-wall-1e16.patch.
