# Closed sets that cut repeated words down: no open machine is settled (28 December 2026)

`tools/c/collapse_ctl.cpp` (trusted C++) builds a closed set of situations for a machine. On each side it remembers the nearest K cells, after
repeated words have been cut down: when C + 1 copies of a word of P0 to P1 cells stand next to each other, one is dropped. With H > 0 each cell also remembers the
last H states that wrote it. This is n-gram CPS with a window that sees past long regular stretches of any small period. If the set closes without a
halt, the machine never halts.

**Result.** All 451 open machines of `holdouts/ranking.json` were tried with eleven settings. No set closed. "Halt" means that the set contains a halt, which
says nothing about the machine. "Limit" means that the set grew past the given number of situations. The machines at the limit in five settings were tried
again with ten times the budget.

| K | C | word lengths | H | halt | limit 2·10^6 | of these, halt within 2·10^7 | still at the limit |
|---|---|---|---|---|---|---|---|
| 24 | 1 | 1 to 24 | 0 | 451 | 0 | | |
| 18 | 1 | 1 to 18 | 1 | 449 | 2 | not tried | 2 |
| 16 | 2 | 1 to 8 | 1 | 448 | 3 | not tried | 3 |
| 12 | 1 | 1 to 12 | 2 | 450 | 1 | not tried | 1 |
| 24 | 3 | 1 to 8 | 0 | 410 | 41 | 39 | 2 |
| 20 | 2 | 1 to 10 | 2 | 407 | 44 | 36 | 8 |
| 24 | 2 | 6 to 12 | 0 | 400 | 51 | 41 | 10 |
| 20 | 2 | 3 to 10 | 1 | 423 | 28 | not tried | 28 |
| 30 | 2 | 6 to 15 | 0 | 356 | 95 | 56 | 39 |
| 30 | 1 | 3 to 30 | 1 | 381 | 70 | not tried | 70 |
| 30 | 1 | 5 to 30 | 0 | 331 | 120 | 53 (of 117 tried) | 67 |

**Does the search work?** On 60 random six-state machines that do not halt in 800 steps it proves 55 (K = 24, C = 2, words up to 12, H = 0), 58 (16, 1, 16, 1) and
60 (20, 2, 10, 2) of them, with a limit of 3·10^5.

**What this means.** Seeing past regular stretches of period up to 30 is not what is missing for any of these machines at these window sizes. A larger window of
this kind is unlikely to help: where the budget was raised, most sets reached a halt. A proof has to use counts or a relation between the two sides of the tape.
