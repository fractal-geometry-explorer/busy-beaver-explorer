# Screen for the parity method

`1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB` was decided because the signal passing its right cells is linear modulo 2:
every pair of cells passes on a running parity of what it receives, so a level is a division by 1 + x, and 2^k levels
are a division by 1 + x^(2^k), one XOR. Arithmetic then jumps through levels that a simulator has to walk.

This screen looks for the same structure in other machines. A cell that passes on a running parity gives its output a
period that is the input's period or twice it, and with 1 + x^(2^k) dividing the signal after 2^k levels the period
doubles only when the distance doubles: **the period of the states crossing a boundary grows linearly with the distance
from the start**. A counter's periods double at every digit instead, and a frozen or repeating tape has a constant period.

    gcc -O2 -o periods tools/parity-screen/periods.c && ./periods MACHINE 300000000 400
    python3 tools/parity-screen/sweep.py LIST          # one machine a line; 458 machines take 200 s on 3 cores

## Result (25 December 2026, the 458 machines then open, 3*10^8 steps each)

Largest least period among the boundaries up to each depth:

| machine | 12 | 25 | 50 | 100 | 200 | 400 | reading |
|---|---|---|---|---|---|---|---|
| `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB` | 20 | 44 | 86 | 164 | 332 | 660 | the solved machine (calibration) |
| `1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---` | 12 | 24 | 48 | 102 | 208 | 420 | **the same structure**, see its folder |
| `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` | 15 | 15 | 16 | 140 | 320 | 320 | irregular growth, not this structure |
| `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` | 5 | 12 | 28 | 60 | >700 | >700 | doubles with every step outwards deeper in: a counter |
| `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE` | 12 | 12 | 28 | 60 | >700 | >700 | the same |

No other machine passes. The screen reads the first 3,000 crossings of each boundary, so it misses a machine whose linear
part starts late, or whose linear signal does not show in the states alone.
