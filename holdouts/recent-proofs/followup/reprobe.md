# Re-probing the block size when an accelerated run stalls

`tools/py/bbtools/rleaccel_reprobe.py` drives `rleaccel_rec.py`. It starts like `rleaccel_rec.py MACHINE auto`
(a short probe of K = 1..6, with and without the back symbol), then checks the run at regular intervals. A run has
stalled when log10(steps) grew by less than 0.5 in the interval, or by less than a quarter of its best interval
since the last switch. The current tape is then converted to every other block size in {1, 2, 3, 4, 5, 6, 8, 10, 12},
with and without the back symbol, and the current run and all conversions race for a short equal time. The furthest
one goes on. A race that keeps the current run doubles the interval, and a switch resets it.

**Converting a tape.** A run of a k-cell block repeated c times is a periodic cell string. If the block's minimal
period p divides the new block size k', it becomes a single run of k'-cell blocks (plus a few cells at its ends). If
p does not divide k', the run would split into alternating blocks, so the conversion is refused when such a run is
long. For the back-symbol machine, the k' cells just behind the head become the back block. A conversion never moves
the machine, so step counts stay exact.

**Checks.** Every conversion is compared with the tape it replaces, cell for cell, without expanding either one.
By the Fine–Wilf theorem, two periodic strings with periods p and q that agree on their first p + q cells agree on
any common length. State, direction and step count are compared too, and a mismatch stops the run.
`tools/tests/test_rleaccel_reprobe.py` covers the rest:
- tape, state, head position and step count after a conversion, and 30,000 steps later, against a direct run (7
  machines, 5 starting settings, 12 targets);
- the BB(5) champion still halts at exactly 47,176,870 steps after conversions at four points;
- a replayed schedule gives the same run.

Separately, 832 conversions on 9 holdouts at K = 1..6 were checked the same way, with no mismatch.

**Does it help?** On the 14 machines below where a 240 s run switched at least once, the same 210 s budget at the
starting setting with no switching reached:

| machine | fixed setting | with re-probing |
|---|---|---|
| `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE` | 10^324 (6b) | 10^1047 |
| `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB` | 10^21.6 (2b) | 10^27.5 |
| `1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---` | 10^9.1 (6b) | 10^15.0 |
| `1RB0LE_0RC---_1RD0LA_1RE0RA_0LF1LD_1LC1RF` | 10^9.1 (6b) | 10^12.6 |
| `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` | 10^14.2 (5b) | 10^18.4 |
| `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` | 10^14.3 (5b) | 10^18.4 |
| `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` | 10^14.8 (5b) | 10^17.9 |
| `1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC` | 10^12.4 (2b) | 10^14.2 |
| `1RB1RD_1LC0LE_1LD0LB_0RB0RA_1RD1LF_0LC---` | 10^8.8 (5b) | 10^10.2 |
| `1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE` | 10^26.7 (2b) | 10^26.7 |
| `1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD` | 10^25.3 (2b) | 10^25.3 |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | 10^18.6 (2b) | 10^18.6 |
| `1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RC---` | 10^27.9 (3b) | 10^25.0 |
| `1RB0RC_0LC0LE_1RA0RD_1LB1RF_1LC1LB_0RA---` | 10^14.1 (4b) | 10^11.1 |

So re-probing helped on 9 machines, made no difference on 3, and lost on 2. Those 2 lost the time spent racing,
and the switch itself was a bad choice. On a 16-machine sample from the 30 s sweep, most runs never stalled by this
rule, and the result matched `rleaccel_rec.py auto`. None of this decides a machine: the runs reach no halt and no
rule that repeats forever.

**New accelerated-run claims** (`holdouts/accel_runs.json`): 240 s runs of the 24 holdouts whose claims came from
Python tools (`rleaccel_rec.py`, Quick_Sim) went deeper on 16 of them. The 9 rows with one setting are plain
`rleaccel_rec.py` runs: they are longer than the earlier claims, or use the back symbol where the earlier run did
not. The 7 rows with a schedule used re-probing. Each claim was rerun on the current `rleaccel_rec.py` with
`--replay`/`--macro`, and gave the same step count (SHA-256 of the decimal digits). Each schedule's sequence of
settings was also run with switches after every 300,000 steps and compared with a direct run, with no mismatch.

| machine | before | now | setting / schedule |
|---|---|---|---|
| `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` | 10^908 (Quick_Sim) | 10^5342 | 6b |
| `1RB0RE_1LC0RA_1RF0RD_---1LE_0LB1LE_1LE1RC` | 10^456 | 10^1437 | 2 |
| `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD` | 10^772 | 10^1214 | 2b |
| `1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE` | 10^519 (Quick_Sim) | 10^1047 | 6b@0, 12b@8385000 |
| `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` | 10^117 | 10^393 | 3b |
| `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` | 10^147 (Quick_Sim) | 10^251 | 6b |
| `1RB0RD_1LC0LE_0RA0LB_1RC1RF_1LB1RD_0RC---` | 10^20.7 (Quick_Sim) | 10^25.0 | 3b@0, 6b@12245000, 3b@18335000, 6b@20390000, 6@20975000 |
| `1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD` | 10^25.2 (Quick_Sim) | 10^25.3 | 2b@0, 12b@20190000, 2b@21060000 |
| `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | 10^15.7 | 10^18.6 | 2b@0, 2@15080000 |
| `1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA` | 10^16.4 | 10^18.4 | 3b |
| `1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---` | 10^14.9 (Quick_Sim) | 10^18.1 | 2b |
| `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` | 10^15.2 | 10^17.9 | 2b |
| `1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE` | 10^16.9 | 10^17.5 | 4b |
| `1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---` | 10^12.1 (Quick_Sim) | 10^15.0 | 6b@0, 8b@13320000 |
| `1RB0LE_0RC---_1RD0LA_1RE0RA_0LF1LD_1LC1RF` | 10^11.9 (Quick_Sim) | 10^12.6 | 6b@0, 12@13610000, 12b@16250000, 12@20215000 |
| `1RB0RC_0LC0LE_1RA0RD_1LB1RF_1LC1LB_0RA---` | 10^11.05 (Quick_Sim) | 10^11.12 | 4b@0, 12b@4410000 |

The 45 claims from `rleaccel.cpp` (10^8 to 10^24) were not rerun. The C++ port makes about 100 times as many macro
steps per second, so a Python run would need its rules to jump much further to beat it.
