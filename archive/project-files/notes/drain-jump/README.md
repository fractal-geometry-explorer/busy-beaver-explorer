# Drain jump ("jump the whole drain in one step"): already in every accelerator (4 Dec 2026)

Asked: add the recipe's era-skip (STACK_REDUCTION_TO_DECISION.md step 3, PR 747) to the C++ accelerator and auto mode.

Finding: it is already there, in all three engines.
- `tools/c/rleaccel.cpp` (PR 732) and `tools/py/bbtools/rleaccel.py`: a proved cycle rule is applied k = min over shrinking runs of (x - min) / c + 1 times in one jump, with the exact step sum.
- `tools/py/bbtools/rleaccel_rec.py` (used by `auto`, PR 744): the same, plus drains whose cycle itself contains a drain (level-2+ rules, Faulhaber step sums), and division drains (shrink by m > 1) through residue splits.

The one case that rleaccel_rec walks one cycle at a time (`once_only`: a split length moved by a non-multiple of its modulus) never fired: 353 holdouts, 15 s each on the first setting of their auto-sweep schedule, 9,980,532 jumps, 0 once-only (meas.tsv: machine, setting, macro, log10 steps, jumps, once-only, same-shape repeats, Collatz jumps, affine jumps). So adding it would gain no depth.

What does still cost cycles (example `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE`, K=2): an outer cycle where one run doubles and another drains by that run's value (x -> 2x+3, y -> y - x - c). That drain is not constant per cycle, so it is not an additive or affine rule; it takes only about log2(y) cycles, so it is cheap by itself, but nothing above it is ever proved, and that machine grows only linearly in macro steps. A "geometric drain" rule would be the next thing to try, and it is not a cheap change.

## Update (4 Dec 2026, item 5 of next-30-20261204): drain jumps, PR 768 (merged)

Measured first: on the four doubling-map targets the same order rule runs only 2.0 cycles in a row (max 17), so a
geometric-drain jump cannot help them (doubling_phases.c stays their deep run). But ~20 other holdouts repeat one
order rule hundreds to 100,000s of times. New rleaccel_rec option `j` (drainjump, implies g) takes k cycles at once
when (Gt-I)^2 (Gt-2I) = 0 (additive cycles and doubling drains), exact k, lengths and step sums. Seven claims deeper,
e.g. 1RB0LF_1LC0LD_1RD1LB_---1RE_0RA1RE_1LA0LE 10^1,788 -> 10^48,250; four open holdouts now at 10^22,434-10^30,105.
Details: holdouts/recent-proofs/followup/drain-jumps.md. Measurement scripts: notes/drain-jump/runlen.py.
