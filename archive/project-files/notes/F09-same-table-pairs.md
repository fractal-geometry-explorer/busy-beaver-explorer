# F09: do the other same-table pairs run in lockstep? (13 November 2026)

The four T63 machines (32883 and sisters) run as shifted copies of one run (observed to 2·10^12 steps, see hand-backs F09-4 and F09-5).
The same test on the three other same-table pairs in F09 found no such relation. All statements are observed, to 3·10^8 steps
of each run, comparing the tapes at every 50th new extreme cell.

| pair | common table, second start state | result |
|---|---|---|
| 30773 `1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE` / 114265 `1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC` | state C, mirrored | **corrected 16 November 2026: a shift.** Compared at matching left-end visits (not at equal steps) the second tape is the first plus one word `10001101` at the right end, to 10^10 steps; proved in Lean given one condition (`holdouts/1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE/lean/Lockstep.lean`, `two_machines`) |
| 104920 `1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---` / 149506 `1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC` | state D, mirrored | different block lists throughout (104920 stops blocks of 189, 633, 40231, ...; 149506 has 117, 1923, 4362, 25413, ...) |
| `1RB0LF_1RC0RB_0RD1LE_0LE0RA_1LC1LA_0LD---` / `1RB0RA_0RC1LD_0LD0RE_1LB1LE_1RA0LF_0LC---` | state B, not mirrored | different runs: at 3·10^8 steps the second has a growing periodic part (runs of 13, 10, 4, 13, 10, 4 blocks, one more copy about every 50 new cells) in front of a frozen rest; the first has no such part |

So for the other four machines nothing suggests that the two members of a pair halt together (rechecked 16 November 2026 by matching visits to either tape end, to 3·10^6 steps: no fixed insertion).
Scratch tools: `pairs/ev.c`, `pairs/cmp.py`, `pairs/rl.py` (not in the repository).
