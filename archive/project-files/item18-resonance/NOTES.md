# Item 18 (leads-50-20261207): timing of the halting chain of the (1110)^n particle machines

Result: timing does not exclude the halt. The plain row `4 2 (4) 5 (3) 5 (2) 1 . 5 (2) 1 . 1 | R` halts after
11,437 steps (Lean kernel, lean/Resonance.lean in all three machine folders; patch merge-train/incoming/item18-resonant-row.patch).
Write-up: README of 1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE, section "Timing of the halting chain".

Files here:
- emissions_start{A,F,D}_1e11.txt.gz: every emission to 1e11 steps, written by an earlier version of py/emissions.c
  (columns: cycle, step, an unused 0, start cell of the frozen runner, its value, touching-right value, nearest 0-block cell).
- plain_halting_rows.txt: halting plain rows from py/plain_scan.c (K = 6 and K = 7 scans), "em=" = emissions before the halt.

Next step suggested: write the emission-to-emission map exactly (frozen row of gaps and forms -> next frozen row) and
look for an invariant of the rows the run produces that keeps them away from a 4-step resonance.
