# One-cycle Collatz rules in `rleaccel_rec.py` (3 Dec 2026)

Residue splits (#713) let a proof use an inner rule that eats a run m > 1 cells per cycle. To do this, the length is
written x = m·w + r. Until now, such a proof had to end with every length equal to its own variable plus a constant,
so that k cycles could be jumped at once. On the Collatz-like holdouts the cycle instead ends like this:

| machine | split | cycle ends with |
|---|---|---|
| `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` | x = 2w + 1 | 3w + 4 |
| `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | x = 8w + 3 | 27w + 24 (three (3e+7)/2 steps) |
| `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` | x = 9w + 4 | 16w + 13 (the 3-adic map) |

These proofs failed with "not own var": 1,865 times on 37 of the 69 holdouts where split proofs start (3 s each).
The residue of the new length is not known in advance, so such a cycle cannot be repeated k times. It is still a
proof, valid for every w at or above the proof's minimums. The accelerator now keeps it as a **Collatz rule**
(`rule[9]`: for each length, a constant plus nonnegative coefficients of the w's) and takes **one cycle per match**
on lengths in its residue class. The step count is the cycle's exact step polynomial evaluated at x. The next cycle
looks up the rules again. A Collatz rule is not used inside other proofs, where plain macro steps are taken instead.
A recorded run (`record=True`, for `rleaccel_lean`) proves none. `--no-collatz` (or `collatz=False`) turns them off.

## Checks

- **Each rule against a direct run.** Every Collatz rule found in 10 s on the 69 machines (233 rules on 33 machines)
  was instantiated at five lengths of its residue class. Its start window was written out as cells and run one step
  at a time for the predicted number of steps, then compared with the predicted end window: tape, head and state
  (`collatz-rules.tsv`). There were 1,165 instances and no mismatch. The check catches errors: changing each predicted
  length by one makes every instance fail.
- `tools/tests/test_rleaccel_rec.py` `test_collatz_rules_against_direct` does the same on three holdouts. All
  accelerator tests pass (rec, motif, reprobe, lean). The Lean recording test now compares a recorded run with a run
  with Collatz rules off, since recorded runs prove none.
- The 14 new records below were rerun with `--macro`, and each gave exactly the same step count.

## Effect

**30 s runs on the 69 machines with split proofs** (block size and back symbol from the #708 sweep;
`collatz-rules.tsv`): Collatz rules were applied on 34 machines. Of those 34, 25 runs went further, 7 got less far
(by at most 760 orders of magnitude, from time spent on proofs), and 2 were unchanged. Largest gains:
`1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` from 10^7329 to 10^40856, and
`1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` from 10^7234 to 10^24361.

**Accelerated-run records**: the 14 machines whose 30 s run was within a factor 1.8 (in log) of their record got
300 s runs. All 14 beat their record (`holdouts/accel_runs.json`), for example:

| machine | before | now (300 s) |
|---|---|---|
| `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` | 10^72810 (rleaccel_rec, 300 s) | 10^116015 |
| `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` | 10^27652 (Quick_Sim) | 10^87649 |
| `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` | 10^41499 (rleaccel.py, 600 s) | 10^93199 |
| `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | 10^27159 (Quick_Sim) | 10^73643 |

None of the runs halted, and Collatz rules give no non-halting verdict, so no machine is decided.
