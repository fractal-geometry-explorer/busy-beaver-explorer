# Ends that repeat, and runs that shadow each other

Written by `tools/endscreen/report.py` from the runs of `tools/endscreen/run.py`; [`tools/endscreen/README.md`](../tools/endscreen/README.md) says what is
measured. Everything here is measured on bounded runs, except where a proof is named.

## Runs that shadow each other

97 transition tables are shared (up to names and mirror) by 260 of the open holdouts, 490 (pair, end) cases. Each member was run for 10^10 steps from
blank tape, with up to six controls: the same table on unrelated tapes. In 251 cases the two runs make the same visits at an end, but
a control does so too, or the visits just repeat: the agreement belongs to the table. **7 cases stand out**:

- **cells**: the widest stretch next to the end in which at least 80% of the later compared visits agree
- **late**: agreement there, in the later half of the **visits** compared
- **self**, **control**: the best agreement of either run with itself shifted, and with a control; "no control" when no control made enough visits

| first | second | end | cells | late | visits | self | control |
|---|---|---|---|---|---|---|---|
| `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` | `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB` | R | 256 | 100.0% | 100 | 0.0% | no control |
| `1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA` | `1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD` | R | 64 | 100.0% | 234 | 0.0% | no control |
| `1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE` | `1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE` | L | 4096 | 100.0% | 17,952 | 14.8% | no control |
| `1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA` | `1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB` | L | 4096 | 100.0% | 17,368 | 2.3% | 55.4% |
| `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` | `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` | L | 64 | 100.0% | 102 | 0.0% | no control |
| `1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---` | `1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB` | R | 256 | 97.2% | 288 | 44.0% | 67.2% |
| `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` | `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` | L | 4096 | 100.0% | 1,142 | 0.0% | no control |

The ends L and R are those of the renamed table that `run.py` prints, not always those of the machine.

What is known about these pairs:

- `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` and `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD`: **proved** in Lean to halt together ([ray-pair](ray-pair/README.md)).
- `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` and `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD`: the tapes differ by one stretch of 7 cells in the middle, and both sides
  of it grow alike. `tailpair.cpp` cannot use that, because the difference is not at an end. Unproved.
- `1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---` and `1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB`: they agree only in about 270 cells at one end. Weak.
- `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` and `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB`: already known; the tapes differ by one more 1 in a run.
- The other three were found by the smaller screens of 25 December. None is proved.

`tailpair.cpp` was run on all 298 pairs of the 608 holdouts that share a table. It closes for two: the ray pair, and the F09 pair that was already proved.

## Ends that repeat

All 458 open holdouts, 10^11 steps. An end repeats if the state and the cells next to it have been the same as P visits earlier for at least a quarter of the logged visits, up
to the last one. 233 ends of 196 machines repeat with a period above 1; 181 more look the same at every visit. **23 of the repeating ends are
the only place where their machine can halt** ([HALT_SIDE.md](HALT_SIDE.md)); they are listed first.

- **cells: period** for each width at which the end repeats
- the other columns are for the widest one: visits in a row that **held**, **different** contents in one period, **trips** in one period that leave these cells (where
  the rest of the tape can interfere), and the step **since** which it holds

| machine | end | halts here | cells: period | held | different | trips | since |
|---|---|---|---|---|---|---|---|
| `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` | R | **yes** | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 101,789 of 566,599 | 2 | 2 | 6.2e+10 |
| `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD` | R | **yes** | 16: 7, 32: 7, 64: 7, 128: 7, 256: 7, 512: 7, 1024: 7, 2048: 7, 4096: 7, 8192: 7, 16384: 7, 32768: 7 | 35 of 181 | 7 | 7 | 2.5e+09 |
| `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | L | **yes** | 16: 3, 32: 3, 64: 3, 128: 3, 256: 3, 512: 3, 1024: 3, 2048: 3, 4096: 3, 8192: 3 | 33 of 111 | 3 | 3 | 3.7e+07 |
| `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` | L | **yes** | 16: 6, 32: 6, 64: 6, 128: 6, 256: 6, 512: 6, 1024: 6, 4096: 6, 8192: 6 | 60 of 355 | 6 | 6 | 8.0e+08 |
| `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC` | L | **yes** | 16: 6, 32: 6, 64: 6, 128: 6, 256: 6, 512: 6, 1024: 6, 2048: 6, 4096: 6 | 108 of 370 | 6 | 6 | 1.6e+09 |
| `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` | R | **yes** | 16: 3, 32: 3, 64: 3, 128: 3, 256: 3, 512: 3, 1024: 3, 2048: 3, 4096: 3 | 81 of 1,132 | 3 | 1 | 2.1e+07 |
| `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` | L | **yes** | 16: 2, 32: 2, 64: 2, 128: 8, 256: 16, 512: 32, 1024: 32 | 53,218 of 60,483 | 32 | 6 | 1.4e+09 |
| `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF` | L | **yes** | 16: 6, 32: 6, 64: 6, 128: 6, 256: 6, 512: 6, 1024: 6 | 42 of 109 | 6 | 6 | 3.8e+08 |
| `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA` | R | **yes** | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2 | 2,578 of 10,276 | 2 | 2 | 3.2e+10 |
| `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB` | L | **yes** | 16: 6, 32: 6, 64: 6, 128: 6, 256: 6, 512: 6, 1024: 6 | 162 of 282 | 6 | 6 | 2.8e+06 |
| `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF` | L | **yes** | 16: 6, 32: 6, 64: 6, 128: 6, 256: 6, 512: 6, 1024: 6 | 42 of 108 | 6 | 6 | 3.8e+08 |
| `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | L | **yes** | 16: 3, 32: 3, 64: 3, 128: 3, 256: 3, 512: 3, 1024: 3 | 48 of 126 | 3 | 3 | 4.0e+07 |
| `1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD` | R | **yes** | 16: 6, 32: 6, 64: 6, 128: 6, 256: 6, 512: 6 | 42 of 119 | 6 | 6 | 3.4e+08 |
| `1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC` | L | **yes** | 16: 10, 32: 10, 64: 10, 128: 10, 256: 10, 512: 10 | 54 of 143 | 10 | 10 | 1.1e+07 |
| `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA` | L | **yes** | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2 | 4,319 of 7,881 | 2 | 2 | 1.0e+10 |
| `1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB` | L | **yes** | 16: 6, 32: 6, 64: 6, 128: 6, 256: 6 | 1,828 of 4,136 | 6 | 6 | 1.5e+10 |
| `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE` | R | **yes** | 16: 3, 32: 3, 64: 3, 128: 3 | 5,172 of 14,445 | 3 | 3 | 2.6e+10 |
| `1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA` | R | **yes** | 16: 6, 32: 6, 64: 6, 128: 6 | 3,456 of 8,222 | 6 | 6 | 1.8e+10 |
| `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` | R | **yes** | 16: 32, 32: 256, 64: 16384 | 114,688 of 149,014 | 16384 | 16384 | 1.5e+09 |
| `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` | R | **yes** | 16: 3, 64: 3 | 3,770 of 14,451 | 3 | 3 | 4.1e+10 |
| `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` | L | **yes** | 16: 6, 32: 6 | 3,139 of 9,042 | 6 | 6 | 2.6e+10 |
| `1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB` | L | **yes** | 16: 6 | 3,292 of 4,193 | 6 | 6 | 7.3e+08 |
| `1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE` | R | **yes** | 16: 3 | 5,133 of 14,614 | 3 | 3 | 2.7e+10 |
| `1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE` | R |  | 16: 8, 32: 16, 64: 32, 128: 64, 256: 128, 512: 256, 1024: 512, 2048: 1024, 4096: 2048, 8192: 4096, 16384: 8192, 32768: 16384 | 66,410 of 91,111 | 16384 | 16384 | 8.3e+08 |
| `1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE` | R |  | 16: 8, 32: 16, 64: 32, 128: 64, 256: 128, 512: 256, 1024: 512, 2048: 1024, 4096: 2048, 8192: 4096, 16384: 8192, 32768: 16384 | 68,332 of 93,033 | 16384 | 16384 | 8.0e+08 |
| `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 109,332 of 126,286 | 2 | 2 | 1.7e+09 |
| `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA` | R |  | 16: 3, 32: 3, 64: 3, 128: 3, 256: 3, 512: 3, 1024: 3, 2048: 3, 4096: 3, 8192: 3, 16384: 3, 32768: 3 | 118,641 of 155,498 | 3 | 3 | 5.6e+09 |
| `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 131,070 of 170,032 | 2 | 2 | 5.3e+09 |
| `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` | R |  | 16: 1, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 53,235 of 61,420 | 2 | 1 | 1.8e+09 |
| `1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---` | L |  | 16: 30, 32: 30, 64: 30, 128: 30, 256: 30, 512: 30, 1024: 30, 2048: 30, 4096: 30, 8192: 30, 16384: 30, 32768: 30 | 131,042 of 1,293,262 | 30 | 1 | 8.2e+10 |
| `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---` | L |  | 16: 30, 32: 30, 64: 30, 128: 30, 256: 30, 512: 30, 1024: 30, 2048: 30, 4096: 30, 8192: 30, 16384: 30, 32768: 30 | 131,042 of 1,293,054 | 30 | 1 | 8.2e+10 |
| `1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 89,832 of 440,994 | 2 | 2 | 7.0e+10 |
| `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF` | L |  | 16: 1, 32: 1, 64: 1, 128: 1, 256: 1, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 31,570 of 110,803 | 2 | 1 | 5.0e+10 |
| `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF` | R |  | 16: 78, 32: 78, 64: 78, 128: 78, 256: 78, 512: 78, 1024: 78, 2048: 78, 4096: 78, 8192: 78, 16384: 78, 32768: 78 | 32,799 of 64,232 | 78 | 34 | 4.6e+10 |
| `1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA` | R |  | 16: 4, 32: 4, 64: 4, 128: 4, 256: 4, 512: 4, 1024: 4, 2048: 4, 4096: 4, 8192: 4, 16384: 4, 32768: 4 | 66,501 of 77,708 | 4 | 4 | 1.9e+09 |
| `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 109,332 of 126,286 | 2 | 2 | 1.7e+09 |
| `1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 12,750 of 23,677 | 2 | 1 | 2.3e+10 |
| `1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 22,823 of 41,555 | 2 | 2 | 2.1e+10 |
| `1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---` | L |  | 16: 8, 32: 16, 64: 32, 128: 64, 256: 128, 512: 256, 1024: 512, 2048: 1024, 4096: 2048, 8192: 4096, 16384: 8192, 32768: 16384 | 66,500 of 91,189 | 16384 | 16384 | 8.3e+08 |
| `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` | L |  | 16: 1, 32: 1, 64: 1, 128: 1, 256: 1, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 131,070 of 149,014 | 2 | 2 | 1.5e+09 |
| `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` | L |  | 16: 2, 32: 4, 64: 4, 128: 4, 256: 4, 512: 4, 1024: 4, 2048: 4, 4096: 4, 8192: 4, 16384: 4, 32768: 4 | 131,068 of 334,797 | 4 | 2 | 3.7e+10 |
| `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF` | L |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 131,070 of 170,436 | 2 | 2 | 5.4e+09 |
| `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB` | L |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 131,070 of 392,964 | 2 | 2 | 4.5e+10 |
| `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` | L |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 106,292 of 138,970 | 2 | 2 | 5.6e+09 |
| `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` | L |  | 16: 3, 32: 3, 64: 3, 128: 3, 256: 3, 512: 3, 1024: 3, 2048: 3, 4096: 3, 8192: 3, 16384: 3, 32768: 3 | 131,069 of 255,532 | 3 | 2 | 2.4e+10 |
| `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` | R |  | 16: 4, 32: 4, 64: 4, 128: 4, 256: 4, 512: 4, 1024: 4, 2048: 4, 4096: 4, 8192: 4, 16384: 4, 32768: 4 | 131,068 of 781,077 | 4 | 4 | 6.3e+10 |
| `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` | R |  | 16: 4, 32: 8, 64: 16, 128: 32, 256: 64, 512: 128, 1024: 256, 2048: 512, 4096: 1024, 8192: 2048, 16384: 4096, 32768: 8192 | 72,203 of 86,067 | 8192 | 8192 | 4.4e+08 |
| `1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF` | L |  | 16: 5, 32: 5, 64: 5, 128: 5, 256: 5, 512: 5, 1024: 5, 2048: 5, 4096: 5, 8192: 5, 16384: 5, 32768: 5 | 131,067 of 221,890 | 5 | 1 | 1.7e+10 |
| `1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` | L |  | 16: 8, 32: 16, 64: 32, 128: 64, 256: 128, 512: 256, 1024: 512, 2048: 1024, 4096: 2048, 8192: 4096, 16384: 8192, 32768: 16384 | 66,516 of 91,254 | 16384 | 16384 | 8.4e+08 |
| `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` | L |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 131,070 of 166,746 | 2 | 2 | 4.6e+09 |
| `1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE` | R |  | 16: 3, 32: 3, 64: 3, 128: 3, 256: 3, 512: 3, 1024: 3, 2048: 3, 4096: 3, 8192: 3, 16384: 3, 32768: 3 | 33,193 of 89,761 | 3 | 3 | 6.1e+10 |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` | L |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 108,654 of 128,645 | 2 | 2 | 2.4e+09 |
| `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF` | L |  | 16: 1, 32: 1, 64: 1, 128: 1, 256: 1, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 56,893 of 102,141 | 2 | 1 | 2.0e+10 |
| `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF` | R |  | 16: 78, 32: 78, 64: 78, 128: 78, 256: 78, 512: 78, 1024: 78, 2048: 78, 4096: 78, 8192: 78, 16384: 78, 32768: 78 | 41,163 of 92,533 | 78 | 34 | 3.3e+10 |
| `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA` | L |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 105,605 of 370,407 | 2 | 2 | 4.9e+10 |
| `1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---` | L |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 12,688 of 23,615 | 2 | 1 | 2.4e+10 |
| `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` | R |  | 16: 3, 32: 3, 64: 3, 128: 3, 256: 3, 512: 3, 1024: 3, 2048: 3, 4096: 3, 8192: 3, 16384: 3, 32768: 3 | 131,069 of 774,793 | 3 | 3 | 6.5e+10 |
| `1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE` | R |  | 16: 4, 32: 4, 64: 4, 128: 4, 256: 4, 512: 4, 1024: 4, 2048: 4, 4096: 4, 8192: 4, 16384: 4, 32768: 4 | 72,932 of 82,766 | 4 | 4 | 1.6e+09 |
| `1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 108,872 of 323,262 | 2 | 2 | 4.6e+10 |
| `1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---` | L |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 125,031 of 408,221 | 2 | 2 | 4.5e+10 |
| `1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA` | L |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 102,747 of 432,924 | 2 | 2 | 6.2e+10 |
| `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` | L |  | 16: 2, 32: 4, 64: 4, 128: 4, 256: 4, 512: 4, 1024: 4, 2048: 4, 4096: 4, 8192: 4, 16384: 4, 32768: 4 | 131,068 of 340,648 | 4 | 2 | 3.8e+10 |
| `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` | L |  | 16: 3, 32: 3, 64: 3, 128: 3, 256: 3, 512: 3, 1024: 3, 2048: 3, 4096: 3, 8192: 3, 16384: 3, 32768: 3 | 131,069 of 250,197 | 3 | 2 | 2.3e+10 |
| `1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---` | L |  | 16: 8, 32: 16, 64: 32, 128: 64, 256: 128, 512: 256, 1024: 512, 2048: 1024, 4096: 2048, 8192: 4096, 16384: 8192, 32768: 16384 | 68,420 of 93,109 | 16384 | 16384 | 8.0e+08 |
| `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---` | R |  | 16: 4, 32: 8, 64: 16, 128: 16, 256: 32, 512: 64, 1024: 128, 2048: 256, 4096: 512, 8192: 1024, 16384: 2048, 32768: 4096 | 102,300 of 115,871 | 4096 | 37 | 6.9e+08 |
| `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` | R |  | 16: 2, 32: 2, 64: 4, 128: 4, 256: 4, 512: 4, 1024: 4, 2048: 4, 4096: 4, 8192: 4, 16384: 4, 32768: 4 | 131,068 of 334,169 | 4 | 2 | 3.7e+10 |
| `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 58,872 of 117,432 | 2 | 2 | 2.0e+10 |
| `1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` | L |  | 16: 8, 32: 16, 64: 32, 128: 64, 256: 128, 512: 256, 1024: 512, 2048: 1024, 4096: 2048, 8192: 4096, 16384: 8192, 32768: 16384 | 68,236 of 93,056 | 16384 | 16384 | 8.2e+08 |
| `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC` | L |  | 16: 4, 32: 8, 64: 16, 128: 32, 256: 64, 512: 128, 1024: 256, 2048: 512, 4096: 1024, 8192: 2048, 16384: 4096, 32768: 8192 | 72,246 of 86,107 | 8192 | 8192 | 4.4e+08 |
| `1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF` | L |  | 16: 5, 32: 5, 64: 5, 128: 5, 256: 5, 512: 5, 1024: 5, 2048: 5, 4096: 5, 8192: 5, 16384: 5, 32768: 5 | 131,067 of 221,824 | 5 | 1 | 1.7e+10 |
| `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF` | L |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 72,165 of 96,303 | 2 | 1 | 8.1e+09 |
| `1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC` | R |  | 16: 3, 32: 3, 64: 3, 128: 3, 256: 3, 512: 3, 1024: 3, 2048: 3, 4096: 3, 8192: 3, 16384: 3, 32768: 3 | 68,017 of 94,193 | 3 | 3 | 5.1e+09 |
| `1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB` | L |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 60,376 of 146,991 | 2 | 2 | 7.1e+10 |
| `1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2, 32768: 2 | 108,654 of 128,645 | 2 | 2 | 2.4e+09 |
| `1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE` | R |  | 16: 4, 32: 4, 64: 4, 128: 4, 256: 4, 512: 4, 1024: 4, 2048: 4, 4096: 4, 8192: 4, 16384: 4, 32768: 4 | 72,929 of 82,764 | 4 | 4 | 1.6e+09 |
| `1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC` | R |  | 16: 3, 32: 3, 64: 3, 128: 3, 256: 3, 512: 3, 1024: 3, 2048: 3, 4096: 3, 8192: 3, 16384: 3 | 33,279 of 52,308 | 3 | 3 | 1.2e+10 |
| `1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE` | R |  | 16: 8, 32: 8, 64: 8, 128: 8, 256: 8, 512: 8, 1024: 8, 2048: 8, 4096: 8, 8192: 8, 16384: 8 | 36 of 129 | 8 | 8 | 1.7e+08 |
| `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB` | L |  | 16: 20, 32: 20, 64: 20, 128: 20, 256: 40, 512: 40, 1024: 40, 2048: 40, 4096: 40, 8192: 40, 16384: 40 | 131,032 of 292,266 | 40 | 11 | 3.1e+10 |
| `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` | L |  | 16: 6, 32: 6, 64: 6, 128: 6, 256: 6, 512: 6, 1024: 6, 2048: 6, 4096: 6, 8192: 6, 16384: 6 | 42 of 269 | 6 | 6 | 1.5e+09 |
| `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE` | R |  | 16: 8, 32: 8, 64: 8, 128: 8, 256: 8, 512: 8, 1024: 8, 2048: 8, 4096: 8, 8192: 8, 16384: 8 | 32 of 143 | 8 | 8 | 2.4e+08 |
| `1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2, 16384: 2 | 50 of 233 | 2 | 2 | 1.9e+09 |
| `1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---` | L |  | 16: 3, 32: 3, 64: 3, 128: 3, 256: 3, 512: 3, 1024: 3, 2048: 3, 4096: 3, 8192: 3, 16384: 3 | 19,037 of 67,256 | 3 | 3 | 6.3e+10 |
| `1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE` | L |  | 16: 8, 32: 8, 64: 8, 128: 8, 256: 8, 512: 8, 1024: 8, 2048: 8, 4096: 8, 8192: 8, 16384: 8 | 40 of 166 | 8 | 8 | 1.8e+08 |
| `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA` | L |  | 16: 8, 32: 8, 64: 8, 128: 8, 256: 8, 512: 8, 1024: 8, 2048: 8, 4096: 8, 8192: 8 | 6,128 of 19,263 | 8 | 8 | 1.8e+10 |
| `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD` | L |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2 | 38 of 135 | 2 | 2 | 1.9e+08 |
| `1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---` | R |  | 16: 6, 32: 6, 64: 6, 128: 6, 256: 6, 512: 6, 1024: 6, 2048: 6, 4096: 6, 8192: 6 | 1,600 of 4,971 | 6 | 4 | 1.8e+09 |
| `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` | R |  | 16: 1, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2 | 12,092 of 19,553 | 2 | 1 | 1.5e+10 |
| `1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB` | R |  | 16: 3, 32: 3, 64: 3, 128: 3, 256: 3, 512: 3, 1024: 3, 2048: 3, 4096: 3, 8192: 3 | 2,373 of 3,952 | 3 | 3 | 5.7e+09 |
| `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---` | L |  | 16: 3, 32: 3, 64: 3, 128: 3, 256: 3, 512: 3, 1024: 3, 2048: 3, 4096: 3, 8192: 3 | 2,424 of 4,050 | 3 | 3 | 5.7e+09 |
| `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` | R |  | 16: 7, 32: 7, 64: 7, 128: 7, 256: 7, 512: 7, 1024: 7, 2048: 7, 4096: 7, 8192: 7 | 95 of 145 | 7 | 7 | 1.8e+07 |
| `1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2, 8192: 2 | 64 of 197 | 2 | 2 | 6.7e+08 |
| `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB` | R |  | 16: 4, 32: 8, 64: 16, 128: 16, 256: 16, 512: 16, 1024: 16, 2048: 16, 4096: 16, 8192: 16 | 56 of 166 | 16 | 4 | 1.0e+08 |
| `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` | L |  | 16: 4, 32: 4, 64: 4, 128: 4, 256: 4, 512: 4, 1024: 4, 2048: 4, 4096: 4, 8192: 4 | 36 of 165 | 4 | 4 | 6.9e+08 |
| `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---` | L |  | 16: 3, 32: 3, 64: 3, 128: 3, 256: 3, 512: 3, 1024: 3, 2048: 3, 4096: 3, 8192: 3 | 2,367 of 3,961 | 3 | 3 | 5.5e+09 |
| `1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---` | L |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2 | 32 of 73 | 2 | 1 | 2.1e+07 |
| `1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---` | L |  | 16: 6, 32: 6, 64: 6, 128: 6, 256: 6, 512: 6, 1024: 6, 2048: 6, 4096: 6 | 269 of 982 | 6 | 4 | 4.5e+07 |
| `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF` | R |  | 16: 1, 32: 4, 64: 8, 128: 32, 256: 64, 512: 128, 1024: 512, 2048: 4096, 4096: 8192 | 43,263 of 54,481 | 3761 | 38 | 4.4e+08 |
| `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` | R |  | 16: 18, 32: 18, 64: 18, 128: 18, 256: 18, 512: 18, 1024: 18, 2048: 18, 4096: 18 | 54 of 225 | 12 | 18 | 4.1e+08 |
| `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` | R |  | 16: 2, 32: 4, 64: 4, 128: 4, 256: 4, 512: 4, 1024: 4, 2048: 4, 4096: 4 | 1,036 of 2,216 | 4 | 2 | 1.1e+10 |
| `1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2 | 112 of 247 | 2 | 2 | 2.2e+08 |
| `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` | R |  | 16: 2, 32: 4, 64: 4, 128: 4, 256: 4, 512: 4, 1024: 4, 2048: 4, 4096: 4 | 1,036 of 2,228 | 4 | 2 | 1.1e+10 |
| `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2 | 36 of 71 | 2 | 2 | 1.1e+07 |
| `1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF` | R |  | 16: 1, 32: 4, 64: 8, 128: 32, 256: 64, 512: 128, 1024: 512, 2048: 4096, 4096: 8192 | 43,263 of 54,481 | 3761 | 38 | 4.4e+08 |
| `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF` | R |  | 16: 1, 32: 4, 64: 8, 128: 32, 256: 64, 512: 128, 1024: 512, 2048: 4096, 4096: 8192 | 43,263 of 54,481 | 3761 | 38 | 4.4e+08 |
| `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC` | R |  | 16: 7, 32: 7, 64: 7, 128: 7, 256: 7, 512: 7, 1024: 7, 2048: 7, 4096: 7 | 4,115 of 11,240 | 7 | 2 | 1.4e+10 |
| `1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2, 2048: 2, 4096: 2 | 36 of 115 | 2 | 2 | 4.7e+08 |
| `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD` | R |  | 16: 7, 32: 7, 64: 7, 128: 7, 256: 7, 512: 7, 1024: 7, 2048: 7 | 3,989 of 7,894 | 7 | 2 | 9.2e+09 |
| `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF` | R |  | 16: 3, 32: 3, 64: 3, 128: 3, 256: 3, 512: 3, 1024: 3, 2048: 3 | 977 of 2,955 | 3 | 3 | 2.7e+10 |
| `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF` | R |  | 16: 78, 32: 78, 64: 78, 128: 78, 256: 78, 512: 78, 1024: 78, 2048: 78 | 57,154 of 105,880 | 78 | 34 | 1.6e+10 |
| `1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC` | L |  | 16: 5, 32: 5, 64: 5, 128: 5, 256: 5, 512: 5, 1024: 5, 2048: 5 | 820 of 3,022 | 5 | 5 | 3.7e+10 |
| `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` | L |  | 16: 4, 32: 4, 64: 4, 128: 4, 256: 4, 512: 4, 1024: 4 | 1,032 of 4,100 | 4 | 3 | 6.9e+10 |
| `1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD` | L |  | 16: 6, 32: 6, 64: 6, 128: 6, 256: 6, 512: 6, 1024: 6 | 66 of 190 | 6 | 6 | 2.4e+08 |
| `1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---` | L |  | 16: 6, 32: 6, 64: 6, 128: 6, 256: 6, 512: 6, 1024: 6 | 360 of 954 | 6 | 4 | 7.0e+07 |
| `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2, 1024: 2 | 401 of 1,508 | 2 | 2 | 1.5e+10 |
| `1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF` | L |  | 16: 6, 32: 6, 64: 6, 128: 6, 256: 6, 512: 6, 1024: 6 | 42 of 108 | 6 | 6 | 3.8e+08 |
| `1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE` | L |  | 16: 3, 32: 3, 64: 3, 128: 3, 256: 3, 512: 3, 1024: 3 | 399 of 819 | 3 | 3 | 6.7e+07 |
| `1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD` | L |  | 16: 16, 32: 64, 64: 256, 128: 1280, 256: 5120, 512: 5120 | 66,078 of 71,729 | 4703 | 132 | 7.8e+06 |
| `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` | R |  | 16: 1, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2 | 225 of 684 | 2 | 2 | 9.5e+09 |
| `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` | R |  | 16: 1, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2 | 556 of 1,251 | 2 | 2 | 2.4e+09 |
| `1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD` | R |  | 16: 6, 32: 6, 64: 6, 128: 6, 256: 6, 512: 6 | 36 of 64 | 6 | 6 | 6.5e+06 |
| `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2 | 103 of 210 | 2 | 2 | 2.3e+07 |
| `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---` | L |  | 32: 7, 64: 7, 128: 7, 256: 7, 512: 7 | 38 of 124 | 7 | 7 | 5.1e+09 |
| `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2 | 41 of 89 | 2 | 2 | 1.9e+05 |
| `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE` | L |  | 16: 7, 32: 7, 64: 7, 128: 7, 256: 7, 512: 7 | 720 of 2,811 | 7 | 2 | 1.0e+09 |
| `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD` | R |  | 16: 6, 32: 6, 64: 6, 128: 6, 256: 6, 512: 6 | 130 of 224 | 6 | 6 | 1.5e+07 |
| `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2, 512: 2 | 127 of 200 | 2 | 2 | 1.8e+07 |
| `1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---` | R |  | 16: 3, 32: 3, 64: 3, 128: 3, 256: 3 | 36 of 70 | 3 | 3 | 5.6e+04 |
| `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD` | R |  | 16: 7, 32: 7, 64: 7, 128: 7, 256: 7 | 54 of 110 | 7 | 7 | 1.0e+07 |
| `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2 | 80 of 138 | 2 | 2 | 4.4e+07 |
| `1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA` | R |  | 16: 4, 32: 8, 64: 16, 128: 16, 256: 16 | 56 of 102 | 16 | 4 | 7.5e+04 |
| `1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC` | L |  | 16: 436, 32: 436, 64: 436, 128: 436, 256: 436 | 113,572 of 114,629 | 404 | 4 | 4.3e+05 |
| `1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2 | 60 of 76 | 2 | 2 | 6.2e+04 |
| `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` | R |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2 | 41 of 91 | 2 | 2 | 9.2e+04 |
| `1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA` | R |  | 16: 436, 32: 436, 64: 436, 128: 436, 256: 436 | 130,636 of 160,341 | 404 | 4 | 3.8e+09 |
| `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` | L |  | 16: 2, 32: 2, 64: 2, 128: 2, 256: 2 | 761 of 1,343 | 2 | 2 | 4.4e+08 |
| `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC` | L |  | 16: 4, 32: 4, 64: 4, 128: 4, 256: 4 | 32,692 of 41,021 | 4 | 4 | 1.8e+09 |
| `1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC` | L |  | 16: 4, 32: 8, 64: 16, 128: 16, 256: 16 | 48 of 93 | 16 | 4 | 7.3e+04 |
| `1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD` | L |  | 16: 436, 32: 436, 64: 436, 128: 436, 256: 436 | 130,636 of 138,926 | 404 | 4 | 3.8e+07 |
| `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` | L |  | 16: 7, 32: 7, 64: 7, 128: 7 | 48 of 107 | 7 | 7 | 1.2e+07 |
| `1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB` | L |  | 16: 5, 32: 5, 64: 5, 128: 5 | 168 of 372 | 5 | 5 | 6.8e+08 |
| `1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---` | R |  | 16: 1, 32: 1, 64: 2, 128: 2 | 37 of 87 | 2 | 2 | 4.5e+07 |
| `1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE` | L |  | 16: 4, 32: 4, 64: 4, 128: 4 | 186 of 303 | 4 | 4 | 1.4e+09 |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LC---` | L |  | 16: 3, 32: 3, 64: 3, 128: 3 | 36 of 44 | 3 | 3 | 6.4e+04 |
| `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` | L |  | 128: 6 | 1,374 of 5,208 | 6 | 6 | 3.6e+10 |
| `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB` | R |  | 16: 2, 32: 2, 64: 2, 128: 2 | 44 of 117 | 2 | 2 | 1.5e+07 |
| `1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD` | L |  | 16: 3, 32: 3, 64: 6, 128: 6 | 36 of 92 | 6 | 4 | 2.8e+05 |
| `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD` | R |  | 16: 2, 32: 2, 64: 2, 128: 2 | 125 of 146 | 2 | 2 | 2.9e+04 |
| `1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD` | R |  | 16: 2, 32: 2, 64: 2 | 65 of 186 | 2 | 2 | 1.7e+08 |
| `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` | L |  | 16: 2, 32: 2, 64: 2 | 56 of 114 | 2 | 2 | 5.1e+06 |
| `1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---` | L |  | 16: 2, 32: 2, 64: 2 | 57 of 111 | 2 | 2 | 3.9e+06 |
| `1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---` | L |  | 16: 2, 32: 2, 64: 2 | 57 of 111 | 2 | 2 | 3.9e+06 |
| `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` | R |  | 16: 2, 32: 2, 64: 2 | 55 of 111 | 2 | 2 | 5.7e+06 |
| `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` | L |  | 16: 3, 32: 3, 64: 3 | 59 of 119 | 3 | 3 | 2.1e+06 |
| `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` | L |  | 16: 3, 32: 3, 64: 3 | 33 of 41 | 3 | 3 | 4.6e+03 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---` | R |  | 16: 2, 32: 2, 64: 2 | 32 of 47 | 2 | 2 | 3.8e+04 |
| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | L |  | 16: 3, 32: 3, 64: 3 | 48 of 106 | 3 | 3 | 7.6e+06 |
| `1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---` | R |  | 16: 2, 32: 2, 64: 2 | 43 of 113 | 2 | 2 | 1.5e+07 |
| `1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---` | L |  | 16: 5, 32: 5, 64: 5 | 173 of 407 | 5 | 5 | 7.2e+08 |
| `1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---` | R |  | 16: 2, 32: 2, 64: 2 | 36 of 86 | 2 | 2 | 5.7e+05 |
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---` | R |  | 16: 2, 32: 2, 64: 2 | 58 of 98 | 2 | 2 | 2.5e+05 |
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---` | R |  | 16: 2, 32: 2, 64: 2 | 62 of 96 | 2 | 2 | 2.7e+05 |
| `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB` | L |  | 16: 2, 32: 2, 64: 2 | 35 of 78 | 2 | 2 | 1.0e+06 |
| `1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---` | L |  | 16: 2, 32: 2, 64: 2 | 58 of 112 | 2 | 2 | 3.6e+06 |
| `1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---` | L |  | 16: 2, 32: 2, 64: 2 | 38 of 77 | 2 | 2 | 1.3e+06 |
| `1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE` | L |  | 16: 5, 32: 5, 64: 5 | 6,693 of 23,714 | 5 | 5 | 3.7e+10 |
| `1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE` | L |  | 16: 5, 32: 5, 64: 5 | 6,080 of 23,693 | 5 | 5 | 4.2e+10 |
| `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` | R |  | 16: 3, 32: 3, 64: 3 | 5,127 of 13,788 | 3 | 3 | 2.5e+10 |
| `1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC` | L |  | 16: 1, 32: 6, 64: 12 | 53 of 87 | 12 | 8 | 4.7e+04 |
| `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` | L |  | 16: 3, 32: 3, 64: 3 | 44 of 101 | 3 | 3 | 4.8e+05 |
| `1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA` | L |  | 16: 3, 32: 3 | 5,274 of 16,995 | 3 | 3 | 3.2e+10 |
| `1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA` | R |  | 16: 2, 32: 2 | 39 of 89 | 2 | 2 | 1.6e+06 |
| `1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA` | R |  | 16: 6, 32: 6 | 163 of 301 | 6 | 6 | 6.9e+06 |
| `1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB` | L |  | 16: 3, 32: 3 | 35 of 46 | 3 | 3 | 3.6e+03 |
| `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` | R |  | 16: 2, 32: 2 | 44 of 151 | 2 | 2 | 8.8e+08 |
| `1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA` | R |  | 16: 8, 32: 512 | 130,560 of 98,842,486 | 182 | 512 | 1.0e+11 |
| `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` | R |  | 16: 8, 32: 512 | 130,560 of 135,397,408 | 182 | 512 | 1.0e+11 |
| `1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD` | R |  | 16: 2, 32: 2 | 44 of 161 | 2 | 2 | 2.7e+09 |
| `1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB` | R |  | 16: 2, 32: 2 | 57 of 108 | 2 | 2 | 1.9e+07 |
| `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---` | R |  | 16: 6, 32: 6 | 90 of 334 | 6 | 6 | 1.0e+09 |
| `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB` | L |  | 16: 6, 32: 6 | 103 of 341 | 6 | 6 | 1.2e+07 |
| `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB` | R |  | 16: 2, 32: 2 | 38 of 48 | 2 | 2 | 1.4e+03 |
| `1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF` | L |  | 16: 2, 32: 2 | 52 of 68 | 2 | 2 | 1.9e+04 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---` | L |  | 16: 6, 32: 6 | 125 of 311 | 6 | 6 | 2.1e+07 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---` | L |  | 16: 6, 32: 6 | 109 of 324 | 6 | 6 | 1.2e+08 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---` | L |  | 16: 6, 32: 6 | 123 of 311 | 6 | 6 | 6.4e+07 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---` | R |  | 16: 2, 32: 2 | 32 of 41 | 2 | 2 | 3.0e+03 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---` | L |  | 16: 6, 32: 6 | 120 of 285 | 6 | 6 | 3.7e+06 |
| `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA` | L |  | 16: 4, 32: 32 | 131,040 of 145,779 | 32 | 32 | 1.0e+09 |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---` | R |  | 16: 2, 32: 2 | 46 of 88 | 2 | 2 | 2.9e+06 |
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` | R |  | 32: 2 | 40 of 136 | 2 | 2 | 8.6e+09 |
| `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` | R |  | 32: 2 | 40 of 136 | 2 | 2 | 8.6e+09 |
| `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---` | R |  | 16: 2, 32: 2 | 40 of 50 | 2 | 2 | 1.6e+03 |
| `1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---` | L |  | 16: 4, 32: 4 | 49 of 93 | 4 | 4 | 5.2e+05 |
| `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---` | L |  | 16: 32, 32: 32 | 899 of 967 | 32 | 7 | 3.7e+04 |
| `1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB` | L |  | 16: 2, 32: 2 | 12,219 of 13,151 | 2 | 2 | 3.9e+07 |
| `1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---` | L |  | 16: 2, 32: 2 | 46 of 123 | 2 | 2 | 1.4e+06 |
| `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` | L |  | 16: 5, 32: 5 | 8,880 of 23,962 | 5 | 5 | 2.5e+10 |
| `1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---` | R |  | 16: 2, 32: 2 | 45 of 177 | 2 | 2 | 1.7e+09 |
| `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC` | R |  | 16: 8, 32: 512 | 130,560 of 44,910,628 | 182 | 512 | 1.0e+11 |
| `1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---` | R |  | 16: 7, 32: 7 | 99 of 353 | 7 | 7 | 2.9e+09 |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---` | R |  | 16: 2, 32: 2 | 40 of 119 | 2 | 2 | 8.5e+06 |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` | R |  | 16: 2, 32: 2 | 54 of 88 | 2 | 2 | 8.9e+04 |
| `1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA` | L |  | 16: 6 | 176 of 302 | 6 | 6 | 7.4e+05 |
| `1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA` | L |  | 16: 2 | 32 of 34 | 2 | 2 | 2.4e+02 |
| `1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD` | L |  | 16: 2 | 34 of 37 | 2 | 2 | 5.9e+02 |
| `1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB` | L |  | 16: 4 | 6,227 of 18,487 | 4 | 4 | 2.9e+10 |
| `1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---` | L |  | 16: 7 | 36 of 49 | 7 | 7 | 6.7e+03 |
| `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` | R |  | 16: 3 | 13,029 of 13,828 | 3 | 3 | 2.5e+07 |
| `1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---` | L |  | 16: 2 | 33 of 37 | 2 | 2 | 5.5e+02 |
| `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---` | R |  | 16: 6 | 198 of 335 | 6 | 6 | 4.4e+05 |
| `1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA` | L |  | 16: 3 | 2,697 of 4,712 | 3 | 3 | 7.3e+09 |
| `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF` | L |  | 16: 2 | 62 of 187 | 2 | 2 | 1.8e+08 |
| `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF` | R |  | 16: 2 | 44 of 50 | 2 | 2 | 6.2e+02 |
| `1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---` | L |  | 16: 6 | 199 of 336 | 6 | 6 | 4.1e+05 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---` | R |  | 16: 2 | 32 of 36 | 2 | 2 | 5.8e+02 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---` | R |  | 16: 2 | 33 of 37 | 2 | 2 | 5.8e+02 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---` | L |  | 16: 6 | 167 of 369 | 6 | 6 | 2.5e+06 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---` | R |  | 16: 2 | 35 of 38 | 2 | 2 | 1.9e+02 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---` | L |  | 16: 6 | 176 of 302 | 6 | 6 | 8.3e+05 |
| `1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---` | L |  | 16: 2 | 44 of 50 | 2 | 2 | 9.0e+02 |
| `1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---` | R |  | 16: 2 | 61 of 184 | 2 | 2 | 1.8e+08 |
| `1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---` | R |  | 16: 8 | 948 of 1,604 | 8 | 7 | 4.2e+08 |
| `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` | L |  | 16: 4 | 94 of 371 | 4 | 4 | 6.7e+08 |
| `1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD` | L |  | 16: 4 | 66 of 247 | 4 | 4 | 8.2e+07 |
| `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---` | L |  | 16: 6 | 227 of 349 | 6 | 6 | 1.5e+05 |
| `1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA` | L |  | 16: 2 | 52 of 187 | 2 | 2 | 5.1e+08 |
| `1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA` | L |  | 16: 4 | 66 of 247 | 4 | 4 | 8.2e+07 |
| `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE` | L |  | 16: 5 | 8,785 of 23,716 | 5 | 5 | 2.5e+10 |
| `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` | R |  | 16: 4 | 12,850 of 26,285 | 4 | 4 | 1.4e+10 |
| `1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC` | L |  | 16: 2 | 32 of 34 | 2 | 2 | 1.2e+02 |
| `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC` | L |  | 16: 4 | 36 of 42 | 3 | 4 | 1.6e+03 |
| `1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE` | R |  | 16: 2 | 350 of 947 | 2 | 2 | 8.2e+08 |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | L |  | 16: 4 | 12,850 of 26,337 | 4 | 4 | 1.4e+10 |

### Same at every visit, and the only place where the machine can halt

At 16 more ends the machine finds the same state and cells at every visit since the step given, and it can halt nowhere else.

| machine | end | cells | held | since |
|---|---|---|---|---|
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` | L | 32768 | 36,955 of 104,075 | 4.2e+10 |
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF` | L | 32768 | 49,133 of 105,044 | 2.3e+10 |
| `1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE` | L | 32768 | 51,961 of 58,625 | 1.3e+09 |
| `1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB` | L | 32768 | 11,350 of 16,326 | 3.4e+10 |
| `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` | R | 32768 | 23,454 of 63,018 | 3.9e+10 |
| `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` | R | 32768 | 131,071 of 322,867 | 3.7e+10 |
| `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA` | R | 32768 | 76,023 of 153,359 | 2.3e+10 |
| `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA` | R | 32768 | 131,071 of 145,778 | 1.0e+09 |
| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | R | 32768 | 131,071 of 216,464 | 1.6e+10 |
| `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | R | 32768 | 131,071 of 360,397 | 4.1e+10 |
| `1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC` | R | 32768 | 127,501 of 154,773 | 3.3e+09 |
| `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` | R | 32768 | 131,071 of 323,473 | 3.5e+10 |
| `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB` | L | 32768 | 131,071 of 323,471 | 3.5e+10 |
| `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` | R | 16384 | 35,809 of 166,762 | 8.8e+10 |
| `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | R | 16384 | 36,587 of 163,797 | 6.0e+10 |
| `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` | L | 1024 | 32,922 of 140,021 | 7.4e+10 |

**No end here is a proof.** In every row some trip of each period leaves the cells compared, so something further in could still change what comes back. A row
with 0 trips at a halting end would be the place to start a proof that the machine never halts, and there is none.

## Can the cycle be proved from the end alone?

For the 39 ends above that are the only place where the machine can halt, the hoped-for proof is: whatever is further in, the head always comes back in a harmless
way. `sealed.cpp` tests it. It keeps the last C cells of the real run and the state in which the head leaves them, replaces the rest of the tape by random cells, and
runs on for up to 200,000 steps, 4,000 times for each C. The numbers are the runs that halt at that end.

**For 24 of the 39 the hoped-for statement is false even with 256 cells kept**: there is a tape that halts. A proof for these has to know what
is further in. For the other 15 no such tape turned up here, which proves nothing: with other
random tapes `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` did halt once in 4,170 tries at 256 cells.

| machine | end | 16 cells kept | 64 | 256 |
|---|---|---|---|---|
| `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA` | R | 0 | 0 | 0 |
| `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` | R | 0 | 0 | 0 |
| `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA` | L | 0 | 0 | 0 |
| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | R | 2 | 0 | 0 |
| `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` | R | 11 | 0 | 0 |
| `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | R | 11 | 0 | 0 |
| `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` | R | 13 | 0 | 0 |
| `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB` | L | 13 | 0 | 0 |
| `1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE` | L | 20 | 0 | 0 |
| `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` | L | 1,048 | 0 | 0 |
| `1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC` | R | 1,153 | 14 | 0 |
| `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` | R | 186 | 16 | 0 |
| `1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB` | L | 582 | 16 | 0 |
| `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA` | R | 1,062 | 21 | 0 |
| `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` | R | 3,585 | 299 | 0 |
| `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE` | R | 499 | 20 | 1 |
| `1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC` | L | 485 | 172 | 4 |
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF` | L | 102 | 22 | 8 |
| `1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE` | R | 497 | 161 | 14 |
| `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` | L | 760 | 195 | 16 |
| `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB` | L | 631 | 113 | 19 |
| `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC` | L | 711 | 129 | 19 |
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` | L | 186 | 59 | 35 |
| `1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB` | L | 322 | 195 | 36 |
| `1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB` | L | 374 | 192 | 37 |
| `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD` | R | 482 | 212 | 67 |
| `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | L | 1,675 | 826 | 69 |
| `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | R | 1,586 | 477 | 70 |
| `1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA` | R | 982 | 553 | 73 |
| `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF` | L | 532 | 240 | 74 |
| `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` | R | 856 | 349 | 79 |
| `1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD` | R | 462 | 194 | 83 |
| `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF` | L | 761 | 318 | 85 |
| `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` | L | 1,155 | 554 | 93 |
| `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | L | 2,394 | 1,017 | 135 |
| `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` | R | 1,549 | 805 | 649 |
| `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA` | R | 1,313 | 1,032 | 891 |
| `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` | R | 2,042 | 1,983 | 1,910 |
| `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` | L | 3,520 | 3,237 | 2,322 |

Three stay at 0 throughout. `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA` and `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA` share a table, and their pages describe many failed attempts to use
just this. `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` is not sealed: a longer search with 20 cells kept found 2 halting tapes in 639,000.

A second attempt looked for a closed regular set of tapes. The automaton for one side was learned from which tapes halt (the idea of
`tools/defectgas/farbeh.cpp`), for all 74 open holdouts that can halt at one end only, from both sides. It never closed, in 468 runs that finished (another 124 grew too
large). As a control, the same programs closed on all 40 of 40 random machines that do not halt early. The scratch programs were not kept.

### A deeper attempt on 14 of them (25 December 2026)

The 15 ends with a 0 in the last column, without the one that halted in another try. **None of the 14 machines is decided.**

- **More made-up tapes** (random, repeated blocks, pieces of the real tape; about 160,000 per width with 128 real cells kept, 320,000 with 64). Five more
  machines halt on such a tape: `1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB`, `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA` and `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` behind 128 real cells,
  `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` and `1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC` behind 64.
- **n-gram sets with unequal sides**, up to 24 cells at the halting end, started from the real tape at step 10^6: reach a halt for all 14.
- **Exact search over all contents further in** (`endgame.cpp`): the end cells are exact, the rest is known by all sequences of answers it can give, with n of
  its cells exact and anything behind them. A run that prints SAFE proves that the machine never halts. No run does, for these 14 or for the other
  60 open holdouts that can halt at one end only (5 of those 60 do not reach the end late enough to be tested). As a control it prints SAFE at 114 of the 120 ends of 60
  random machines that sweep between two growing ends, and it does not for the five-state champion, which does halt.
- **The same search from below**, with 40 real cells kept and the rest exchanged each time the head reaches a new cell, finds a true halting play for 9 of the 14.
  So no proof that remembers only 40 end cells at those moments can work for them:

  | machine | exact cells needed in the rest |
  |---|---|
  | `1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA` | 3 |
  | `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` | 5 |
  | `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | 6 |
  | `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` | 6 |
  | `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB` | 6 |
  | `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | 7 |
  | `1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC` | 8 |
  | `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` | 11 |
  | `1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB` | 23 |

  A second program that tries every tape one by one agrees for the first eight, including that one cell less is not enough. The last is too large for it.
- **The last five**: `1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE`, `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF`, `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` and the pair
  `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA` / `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA`. Here the search was repeated with a rest made only of pieces of 8, 12 or 16 cells that can occur beside the
  head (`pieces.cpp`; for the pair on the first machine only). It still finds losing plays, up to n = 11, 15, 21 and 60, where time or memory ran out. These plays may be false: from below no true one was found, up to n = 13, 20, 21 and 36.
