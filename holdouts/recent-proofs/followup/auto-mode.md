# Best-mode accelerator: `rleaccel_rec.py MACHINE auto` (3 Dec 2026)

`tools/py/bbtools/rleaccel_auto.py` runs every setting our run-length accelerators have and keeps whichever goes
furthest. `python3 tools/py/bbtools/rleaccel_rec.py MACHINE auto SECONDS` is the entry point (the old block-size
probe is now `probe` / `probe2`).

## What it tries

A *setting* is a label: block size K, then `b` (back symbol) or `bW` (W blocks carried behind the head), then `m` for
a motif tape (repeated words of any width, #714), then `:` and rule options: `a` keeps all affine rules, `o` none
(default: only exponential ones, #721), `s` turns residue splits off (#713), `c` turns one-cycle Collatz rules off
(#741). Examples: `6b2`, `2m`, `8b3:o`.

1. **Opening** (a quarter of the time): 30 settings (K = 1, 2, 3, 4, 5, 6, 8 with back width 0 to 3, and motif
   tapes at K = 1, 2) start from blank tape. Successive halving: each round every survivor gets the same time, the
   better half goes on, and every round costs the same.
2. **Main run**: the winner runs on. When log10(steps) stops growing (less than 0.5 per window, or under a quarter of
   its best window), its tape is converted to every other setting (K up to 12, back width 0 to 3, motif tapes at
   K = 1, 2, 3, and the same setting with each rule option toggled). The conversions, the current run and the
   runner-up of the last race (both keeping their proved rules) race by successive halving, and the furthest goes on.
3. The run carries its **schedule** (`6b2@0,4b2@4283000`: settings and the macro steps where it switched), and
   `rleaccel_auto.py MACHINE --replay SCHEDULE --macro N` reproduces it exactly.

Nothing new is trusted: a run is a sequence of `rleaccel_rec` runs joined by conversions, and each conversion is
checked cell for cell against the tape it replaces (`rleaccel_reprobe.convert`, now with back widths up to any W and
motif tapes on either side), with the same state, direction and step count.

## Checks

`tools/tests/test_rleaccel_auto.py`:
- more than 300 conversions (from K = 1, 2b, 3b2, 2m, 4b3 to every setting at K = 1, 2, 3, 5, 6 with back width 0 to
  3 and motif tapes), on 6 machines, compared with a direct run after the conversion and 20,000 steps later;
- the BB(5) champion halts at exactly 47,176,870 steps after four conversions (`2b`, `3b2`, `2m`, `6b3:s`, `4`), and
  again when that schedule is replayed; `auto` on it halts at the same step;
- `auto` runs replayed from their schedules give the same step count and tape;
- the earlier reprobe tests still pass.

## Sweep of the 608 holdouts

`auto-sweep.tsv`: 120 s per machine. **No halt and no non-halting verdict.** Two machines did not finish inside the
210 s hard limit (`1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD`, `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA`).

Which settings won the opening: back width 3 on 202 machines, 2 on 133, 1 on 176, none on 95; K = 8 on 261, 6 on
133. A wide back window (2 or 3 blocks) appears in 411 of the 606 schedules, motif tapes in 2. 466 runs switched at
least once. A switch to the *same* setting with a rule option toggled was chosen in 312 runs, all of them below
10^30 steps: a conversion starts with no rules and no remembered shapes, so on a stalled run it often works as a
fresh start, whatever the option.

**Records.** Each of the 96 runs that beat its machine's accelerated-run claim (or, with none, the deepest "No halt
in ..." claim by at least a factor of 10) was replayed from its schedule to the same macro step: same step count
(digits and SHA-256) in all 96. Then one-cycle Collatz rules (#741) merged, which `rleaccel_rec` now proves by
default, so the 90 runs on machines with a `holdouts/` folder were replayed again on the current code:

- 22 schedules replayed as they are (Collatz rules on). At the same macro step most reach the same depth, and four
  go much deeper but take longer: `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` 10^37,140 → 10^186,632 (2,145 s),
  `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE`, `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA`,
  `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` (10^74,000 to 10^80,000 in 4 to 5 min).
- The other 68 took more than 50 minutes with Collatz rules on (the first, `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA`,
  did not finish), so they were replayed with every setting given the `:c` option (Collatz rules off), which is the
  original run: all 68 give the original step count exactly.

`accel_runs.json` takes each replay that beats the current entry (or the deepest claim by a factor of 10 where there
is none): 16 entries replaced, 63 added. 11 runs were not taken: Collatz-rule runs merged in the meantime
(#741) already reach further on those machines. Rows over 10^100 or replacing an entry, as found in the sweep:

| machine | before | now (120 s) | schedule |
|---|---|---|---|
| `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA` | none | 10^70,398 | 4b2@0 |
| `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE` | 10^41,433 (rleaccel.py) | 10^51,304 | 2b2@0 |
| `1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF` | 10^49,522 (rleaccel.py) | 10^51,301 | 2b2@0 |
| `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` | 10^49,665 (rleaccel.py) | 10^50,313 | 2b2@0 |
| `1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF` | 10^46,707 (rleaccel.py) | 10^50,170 | 2b@0 |
| `1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA` | 10^43,889 (rleaccel.py) | 10^50,164 | 2b2@0 |
| `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | 10^41,681 (rleaccel.py) | 10^50,101 | 1b3@0 |
| `1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA` | 10^46,426 (rleaccel.py) | 10^49,617 | 2b3@0 |
| `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` | none | 10^49,096 | 2b2@0 |
| `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` | 10^46,755 (rleaccel.py) | 10^49,072 | 2b@0 |
| `1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---` | 10^28,643 (Quick_Sim) | 10^46,653 | 3b2@0 |
| `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` | 10^32,352 (Quick_Sim) | 10^39,852 | 2b@0 |
| `1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---` | 10^25,136 (Quick_Sim) | 10^39,215 | 6b3@0 |
| `1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---` | 10^24,513 (Quick_Sim) | 10^38,669 | 6b3@0 |
| `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | 10^27,159 (Quick_Sim) | 10^37,598 | 2b@0 |
| `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` | 10^27,652 (Quick_Sim) | 10^37,140 | 2b@0 |
| `1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA` | none | 10^32,821 | 6b2@0 |
| `1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC` | 10^20,543 (Quick_Sim) | 10^32,509 | 6b@0 |
| `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD` | none | 10^23,341 | 2b3@0 |
| `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA` | 10^16,374 (Quick_Sim) | 10^22,053 | 6b2@0 |
| `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` | 10^14,109 (Quick_Sim) | 10^20,372 | 2b@0 |
| `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD` | none | 10^18,468 | 4b2@0 |
| `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | 10^6,277 (rleaccel_rec.py) | 10^17,951 | 8b3@0 |
| `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | 10^2,505 (Quick_Sim) | 10^15,485 | 4b@0 |
| `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | none | 10^13,190 | 4b@0 |
| `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` | 10^3,922 (rleaccel_rec.py) | 10^12,116 | 6b@0 |
| `1RB0RC_1RC---_1LD1RE_1LE0LD_1RA0LF_0RC0RB` | 10^4,169 (Quick_Sim) | 10^10,050 | 2b3@0 |
| `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` | none | 10^9,603 | 6b3@0 |
| `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` | 10^2,004 (Quick_Sim) | 10^9,069 | 8b@0 |
| `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` | none | 10^7,514 | 1b@0 |
| `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC` | none | 10^6,475 | 6b2@0, 4b2@4283000 |
| `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` | 10^5,342 (rleaccel_rec.py) | 10^6,366 | 8b@0 |
| `1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC` | none | 10^6,157 | 8b@0, 12b@6321000 |
| `1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB` | none | 10^6,130 | 4b@0 |
| `1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---` | none | 10^5,233 | 3b@0 |
| `1RB1RA_0LC0RA_1RC1LD_0LB1LE_1LF0RC_---0LD` | none | 10^2,911 | 3b@0 |
| `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB` | 10^1,822 (Quick_Sim) | 10^1,866 | 8b3@0, 12b2@6150000 |
| `1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA` | none | 10^1,385 | 8@0 |
| `1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE` | none | 10^1,117 | 2@0 |
| `1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB` | none | 10^1,051 | 2b@0 |
| `1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD` | none | 10^382 | 4b2@0 |
| `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA` | none | 10^350 | 4b2@0 |
| `1RB1LC_1LA1RF_0RD1RD_0RA0LE_1LA0LE_0RC---` | 10^38 (rleaccel.cpp) | 10^137 | 6b@0 |
| `1RB0LE_0RC---_1RD0LA_1RE0RA_0LF1LD_1LC1RF` | 10^13 (rleaccel_reprobe.py) | 10^13 | 8b3@0, 12b2@6726000, 12b2:o@13838000 |

The other 46 new entries are between 10^9 and 10^28 on machines with only a direct-run claim before.

Several machines have deeper claims from machine-specific analyses (e.g. the region-memo accelerator, 10^130,329 on
`1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA`); those stay their deepest claims; only accelerated-run entries change.

**What made the difference.** Almost every large gain comes from the opening alone, a setting earlier sweeps did not
try on that machine: two or three blocks behind the head at K = 2 to 8 (the #723 sweep tried 2-block windows only at
the K the #708 probe had chosen). Re-probing helps mostly on machines that stay below 10^30.
