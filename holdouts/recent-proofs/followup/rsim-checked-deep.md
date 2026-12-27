# Deep bounds proved by the checked accelerated simulator (2 and 3 Dec 2026)

The accelerated runs in `holdouts/accel_runs.json` (`rleaccel_rec.py`, `rleaccel.py`, Quick_Sim) are trusted
computation. `tools/py/bbtools/rleaccel_lean.py` turns each rule of `rleaccel_rec.py` into a Lean theorem, but the run that
chains the rules (10^5 to 10^6 macro steps, counts with tens of thousands of digits) is far too long for the
kernel to replay.

The repository already has an accelerated simulator whose every move is proved: `tools/lean/TM/RSim.lean` (runs of a
word, crossing rules checked by a run of the machine, and jumps over many periods, each checked by running one period
symbolically with the counts as linear forms). Its theorem `run_ok` says that if the run accounts for N steps, the
machine makes N steps from blank tape. So far it had been used for short bounds (10^8 to 8·10^15 steps). Compiled,
it goes much deeper.

## Deeper bounds (3 Dec 2026)

Each of the 69 machines got a 600 s sweep (20 times the first pass) and then a native check at a round exponent just
below the depth reached (`tools/lean/sweep/deepjob.py`, four long-run jobs in parallel; per-machine depth at 30, 120,
300 and 600 s in `rsim-checked-deep-600s.tsv`). **All 69 checks passed**; 68 bounds are deeper, and one
(`1RB0RD_1RC0RA_0LA0LE_1LC1RF_1LA1LC_0RB---`, 10^20) did not get further. The deepest is now
`1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` at **10^201000**; 11 machines are past 10^90000, 43 past 10^10000 and 54 past 10^1000.

The depth grows roughly like the square root of the time for the fast machines (10^27042 at 30 s, 10^201320 at 600 s
for the deepest): the number of jumps per decade is about constant and the cost of a jump grows with the digits of the
counts. So another 4x in depth would take about 16x the time (2 to 3 hours per check). The machines below 10^100 grow
slowly with time; they need a better accelerator, not more time. A check runs the same run with the transition table
specialized, and took 0.4 to 0.9 times the sweep time (each check here ran with three others on a 4-core machine; the
check times are those, so a check alone is faster).

| machine | before | now | check time |
|---|---|---|---|
| `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` | 10^21396 | 10^201000 | 516 s |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---` | 10^16186 | 10^187000 | 499 s |
| `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` | 10^9599 | 10^121000 | 486 s |
| `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` | 10^7381 | 10^118000 | 523 s |
| `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` | 10^100000 | 10^108000 | 333 s |
| `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE` | 10^7525 | 10^106000 | 509 s |
| `1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---` | 10^6491 | 10^102000 | 274 s |
| `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | 10^6240 | 10^102000 | 312 s |
| `1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---` | 10^4798 | 10^96400 | 252 s |
| `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` | 10^5385 | 10^95200 | 250 s |
| `1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE` | 10^6272 | 10^91300 | 478 s |
| `1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC` | 10^7443 | 10^86900 | 464 s |
| `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC` | 10^5211 | 10^62300 | 431 s |
| `1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC` | 10^4051 | 10^62300 | 240 s |
| `1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF` | 10^3742 | 10^56800 | 267 s |
| `1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---` | 10^3636 | 10^55100 | 329 s |
| `1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---` | 10^2981 | 10^52400 | 210 s |
| `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | 10^2535 | 10^49500 | 306 s |
| `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF` | 10^2887 | 10^46000 | 267 s |
| `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA` | 10^2796 | 10^45700 | 299 s |
| `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` | 10^2680 | 10^44300 | 329 s |
| `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | 10^3419 | 10^43100 | 395 s |
| `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---` | 10^1911 | 10^42300 | 253 s |
| `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` | 10^2253 | 10^40800 | 263 s |
| `1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA` | 10^2758 | 10^40700 | 268 s |
| `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` | 10^2803 | 10^40500 | 334 s |
| `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` | 10^2947 | 10^39000 | 376 s |
| `1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA` | 10^2576 | 10^37300 | 298 s |
| `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA` | 10^1741 | 10^37300 | 163 s |
| `1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---` | 10^1563 | 10^37000 | 223 s |
| `1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---` | 10^2496 | 10^36900 | 292 s |
| `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` | 10^1836 | 10^36300 | 202 s |
| `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` | 10^2205 | 10^28800 | 378 s |
| `1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---` | 10^1622 | 10^28300 | 152 s |
| `1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---` | 10^1458 | 10^27700 | 139 s |
| `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC` | 10^1581 | 10^26900 | 131 s |
| `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` | 10^1559 | 10^25300 | 371 s |
| `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB` | 10^1537 | 10^24900 | 382 s |
| `1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---` | 10^922 | 10^22800 | 199 s |
| `1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---` | 10^1185 | 10^21900 | 160 s |
| `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` | 10^1420 | 10^20100 | 412 s |
| `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA` | 10^891 | 10^17300 | 274 s |
| `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA` | 10^591 | 10^10200 | 284 s |
| `1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA` | 10^577 | 10^9640 | 291 s |
| `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | 10^450 | 10^8580 | 186 s |
| `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE` | 10^295 | 10^4990 | 195 s |
| `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD` | 10^962 | 10^4290 | 657 s |
| `1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD` | 10^935 | 10^4190 | 622 s |
| `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` | 10^930 | 10^4100 | 625 s |
| `1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA` | 10^212 | 10^3200 | 268 s |
| `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB` | 10^129 | 10^2430 | 280 s |
| `1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA` | 10^123 | 10^2320 | 282 s |
| `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---` | 10^126 | 10^2250 | 363 s |
| `1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---` | 10^361 | 10^1920 | 474 s |
| `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE` | 10^103 | 10^459 | 521 s |
| `1RB0LF_1LC0LD_1RD1LB_---1RE_0RA1RE_1LA0LE` | 10^66 | 10^454 | 266 s |
| `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` | 10^56 | 10^322 | 102 s |
| `1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE` | 10^72 | 10^317 | 253 s |
| `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD` | 10^63 | 10^289 | 109 s |
| `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA` | 10^48 | 10^284 | 132 s |
| `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD` | 10^39 | 10^234 | 129 s |
| `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE` | 10^51 | 10^214 | 137 s |
| `1RB0RE_1LC0RA_1RF0RD_---1LE_0LB1LE_1LE1RC` | 10^43 | 10^174 | 94 s |
| `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` | 10^26 | 10^86 | 127 s |
| `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` | 10^23 | 10^86 | 138 s |
| `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` | 10^20 | 10^82 | 344 s |
| `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` | 10^27 | 10^78 | 130 s |
| `1RB1RD_1LC0LE_1LD0LB_0RB0RA_1RD1LF_0LC---` | 10^25 | 10^27 | 7 s |
| `1RB0RD_1RC0RA_0LA0LE_1LC1RF_1LA1LC_0RB---` | 10^20 | unchanged | 5 s |

## The machines without an accelerated run (27 December 2026)

281 more open machines, whose bound in Lean was still 10^7 steps and which the passes above did not try, 15 s each
(`rsim-checked-sweep-27dec.tsv`; the exponent is within one).

| steps reached in 15 s | machines |
|---|---|
| ≥ 10^100 | 8 |
| 10^20 to 10^100 | 5 |
| 10^11 to 10^20 | 18 |
| 10^9 or 10^10 | 99 |
| < 10^9 | 128 |
| no result within 100 s (five looked at: no jump, every step is made one by one) | 23 |

No run halted. Bounds proved for 17 of them (`rsim_long`, `lean/check_big.sh`). Left out are machines other work
was on, or whose Lean bound was already larger, such as `1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD` (2^1221241 steps by its
stack map). The compiled check is a few times as fast as the sweep.

| machine | bound | check time |
|---|---|---|
| `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD` | 10^40000 | 251 s |
| `1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---` | 10^30000 | 242 s |
| `1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---` | 10^25000 | 272 s |
| `1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC` | 10^20000 | 356 s |
| `1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC` | 10^5000 | 161 s |
| `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB` | 10^1500 | 124 s |
| `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA` | 10^800 | 156 s |
| `1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA` | 10^400 | 320 s |
| `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | 10^200 | 135 s |
| `1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF` | 10^60 | 53 s |
| `1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF` | 10^25 | 74 s |
| `1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---` | 10^24 | 180 s |
| `1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---` | 10^23 | 99 s |
| `1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC` | 10^22 | 102 s |
| `1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE` | 10^15 | 4 s |
| `1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB` | 10^15 | 4 s |
| `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---` | 10^12 | 3 s |

## First pass (2 Dec 2026)

### Sweep

`tools/lean/sweep/rsim_sweep.sh 30 MACHINE...` (the run of `run_ok`, compiled, 30 s per machine) on the 128
machines with an accelerated-run claim (`rsim-checked-sweep.tsv`):

| steps reached in 30 s | machines |
|---|---|
| ≥ 10^1000 | 44 |
| 10^100 to 10^1000 | 11 |
| 10^20 to 10^100 | 14 |
| < 10^20 | 59 |

No run halted or got stuck. The furthest was `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` at 10^23774. The sweep
program proves nothing by itself. A bound becomes a theorem when a file evaluates the same run with `native_decide`.

### Bounds proved (superseded by the table above)

For the 68 other machines past 10^20 in the sweep, E is 90% of the digits the sweep reached; each check
(with the shared library's code compiled once) took under 30 s, so all of these can go much further.

`holdouts/rsim_deep.py MACHINE E` writes `lean/RSimRun.lean`, `lean/RSimLong.lean` (`rsim_long`: no halt in the
first 10^E steps) and `lean/check_big.sh` (the check with compiled code loaded, `tools/lean/check_native.sh`).

| machine | bound | check time |
|---|---|---|
| `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` | 10^100000 | about 5 minutes |
| `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` | 10^21396 | 15 s |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---` | 10^16186 | 14 s |
| `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` | 10^9599 | 15 s |
| `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE` | 10^7525 | 17 s |
| `1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC` | 10^7443 | 12 s |
| `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` | 10^7381 | 11 s |
| `1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---` | 10^6491 | 6 s |
| `1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE` | 10^6272 | 10 s |
| `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | 10^6240 | 13 s |
| `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` | 10^5385 | 6 s |
| `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC` | 10^5211 | 17 s |
| `1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---` | 10^4798 | 5 s |
| `1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC` | 10^4051 | 8 s |
| `1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF` | 10^3742 | 7 s |
| `1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---` | 10^3636 | 11 s |
| `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | 10^3419 | 12 s |
| `1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---` | 10^2981 | 8 s |
| `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` | 10^2947 | 14 s |
| `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF` | 10^2887 | 9 s |
| `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` | 10^2803 | 12 s |
| `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA` | 10^2796 | 8 s |
| `1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA` | 10^2758 | 8 s |
| `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` | 10^2680 | 11 s |
| `1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA` | 10^2576 | 13 s |
| `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | 10^2535 | 6 s |
| `1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---` | 10^2496 | 12 s |
| `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` | 10^2253 | 7 s |
| `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` | 10^2205 | 18 s |
| `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---` | 10^1911 | 6 s |
| `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` | 10^1836 | 5 s |
| `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA` | 10^1741 | 6 s |
| `1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---` | 10^1622 | 5 s |
| `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC` | 10^1581 | 5 s |
| `1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---` | 10^1563 | 7 s |
| `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` | 10^1559 | 14 s |
| `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB` | 10^1537 | 16 s |
| `1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---` | 10^1458 | 6 s |
| `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` | 10^1420 | 16 s |
| `1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---` | 10^1185 | 7 s |
| `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD` | 10^962 | 28 s |
| `1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD` | 10^935 | 24 s |
| `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` | 10^930 | 25 s |
| `1RB0LC_1LA1RE_1LD1RE_1RE0LA_0RA1RF_0RB---` | 10^922 | 6 s |
| `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA` | 10^891 | 7 s |
| `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA` | 10^591 | 14 s |
| `1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA` | 10^577 | 10 s |
| `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | 10^450 | 8 s |
| `1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---` | 10^361 | 9 s |
| `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE` | 10^295 | 9 s |
| `1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA` | 10^212 | 13 s |
| `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB` | 10^129 | 9 s |
| `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---` | 10^126 | 13 s |
| `1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA` | 10^123 | 9 s |
| `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE` | 10^103 | 13 s |
| `1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE` | 10^72 | 9 s |
| `1RB0LF_1LC0LD_1RD1LB_---1RE_0RA1RE_1LA0LE` | 10^66 | 9 s |
| `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD` | 10^63 | 6 s |
| `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` | 10^56 | 6 s |
| `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE` | 10^51 | 7 s |
| `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA` | 10^48 | 5 s |
| `1RB0RE_1LC0RA_1RF0RD_---1LE_0LB1LE_1LE1RC` | 10^43 | 5 s |
| `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD` | 10^39 | 5 s |
| `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` | 10^27 | 6 s |
| `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` | 10^26 | 7 s |
| `1RB1RD_1LC0LE_1LD0LB_0RB0RA_1RD1LF_0LC---` | 10^25 | 4 s |
| `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` | 10^23 | 4 s |
| `1RB0RD_1RC0RA_0LA0LE_1LC1RF_1LA1LC_0RB---` | 10^20 | 6 s |
| `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` | 10^20 | 7 s |

A later run of its twin's table (27 December): `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---`, 10^30,000 steps, 326 s (10^40,161 in 600 s with the
compiled sweep, not checked in Lean). Before, Lean had 10^7 steps for it.

The trust level is "Lean (native)": the kernel checks the proofs of every move and of `run_ok`, and compiled
code evaluates the run.
