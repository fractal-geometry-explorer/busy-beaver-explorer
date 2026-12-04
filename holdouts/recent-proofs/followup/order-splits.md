# Order splits: one rule for a "geometric drain" (4 Dec 2026)

`tools/py/bbtools/rleaccel_rec.py` option `ordsplit=True` (`--order` on the command line, `g` in an `rleaccel_auto`
setting such as `2:g`). Off by default, so every schedule recorded before keeps replaying to the same step count.

## The cycle it was made for

`1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` at K = 2 keeps two runs whose total grows only slowly. In each cycle of
about 14 macro steps, an inner rule moves one run into the other, two cells at a time, until the *shorter* of two
runs is used up; the cycle ends with

    x -> x - y - 6,   y -> 2y + 7

(the second run doubles and the first pays for it; e.g. 7977, 105 -> 7866, 217 -> 7643, 441 -> 7196, 889 -> ...).
The prover could not take this cycle: the inner rule shrinks two runs, so its jump count is the smaller of two
symbolic lengths, and the cycle ends with a negative coefficient. Every cycle was walked as plain macro steps.

## What changed

When a proof fails, it is redone with every comparison that the minimums cannot settle decided by the current
concrete lengths, each decision kept as a linear condition of the rule (sum of a_u w_u + c >= 0):
- which of two runs an inner rule drains first (the jump count is then the chosen one, a linear expression);
- whether a length with a negative coefficient, such as x - y - 6, is still at least 1;
- whether an inner rule's minimums hold for a symbolic length.

The rule holds on the region its conditions cut out (every branch of the symbolic replay depended only on them). It
is applied one cycle at a time, like a one-cycle Collatz rule, only when the concrete lengths meet every condition;
its lengths may end with any signs, and its step count is the exact step polynomial. It is not used inside other
proofs. Proving the same rule again at a shape (because it did not apply there) now counts as a failed proof when
the option is on.

## Checks

- Direct runs: on 31 holdouts where the new rules fire before 2*10^9 steps, the tape, state and head were compared
  with a direct simulation after the first 20 order-rule applications and every 50th after that, up to 3*10^9 steps:
  1,004 comparisons, no mismatch (11 more machines were too slow at one macro step per check to finish).
- `tools/tests/test_rleaccel_rec.py`: `test_order_split_against_direct` (three holdouts, against direct runs) and
  `test_order_split_off_by_default`. `tools/tests/test_rleaccel_auto.py`: `g` is one of the option variants.

## Depth gains

The new rules fire on 63 of the 608 holdouts (5 s per machine, at the first setting of its `auto-sweep.tsv` schedule,
else K = 2 with and without the back symbol). `order-splits.tsv`: 50 s per machine at that setting, without and with
order splits. 37 go more than 0.5 orders of magnitude deeper, 9 go less deep (a one-cycle rule can take the place of
a proof that would have succeeded later), 17 are about the same. So `auto` tries `g` as one more option variant when
a run stalls, rather than turning it on everywhere.

| machine | without | with (50 s) |
|---|---|---|
| `1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA` (K = 8, back) | 10^2,966 | 10^17,462 |
| `1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB` (K = 2) | 10^26,985 | 10^31,255 |
| `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA` (K = 2, 3 back) | 10^28,660 | 10^31,438 |
| `1RB0RE_1LC1RD_1LA0LC_0RA1RF_1RD0LB_1RA---` (K = 6, 2 back) | 10^1,267 | 10^2,615 |
| `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC` (K = 2) | 10^14,385 | 10^15,259 |
| `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` (K = 2) | 10^17.1 | 10^17.5 |

The machine the rule was made for gains little: its cycle is a doubling map with wrap-around (two runs with a
near-constant total, like x -> 2x mod N), so the rule saves only a constant factor per cycle and nothing above it
can be proved.

## Records

Seven 120 s runs beat their machine's accelerated-run claim; each was replayed from its schedule to the same macro
step with the same step count (digits and SHA-256), and `accel_runs.json` takes them:

| machine | before | now | schedule |
|---|---|---|---|
| `1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA` | 10^19,059 (Quick_Sim) | 10^41,884 | `8b:g@0` |
| `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC` | 10^6,475 | 10^23,003 | `2:g@0` |
| `1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA` | 10^1,385 | 10^11,595 | `2@0` (no order splits: K = 2 alone beats the sweep's `8:c`) |
| `1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE` | 10^1,117 | 10^1,700 | `2:g@0` |
| `1RB0RC_0LC0LE_1RA0RD_1LB1RF_1LC1LB_0RA---` | 10^16.3 | 10^18.8 | `8b3:g@0` |
| `1RB0RD_1RC0RA_0LA0LE_1LC1RF_1LA1LC_0RB---` | 10^15.2 | 10^18.1 | `8b3:g@0` |
| `1RB1RD_1LC0LE_1LD0LB_0RB0RA_1RD1LF_0LC---` | 10^17.2 | 10^17.5 | `8b3:g@0` |

None of these runs halts or finds a rule that repeats forever.
