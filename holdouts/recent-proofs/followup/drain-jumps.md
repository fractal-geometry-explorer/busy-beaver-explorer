# Drain jumps: many cycles of an order-split rule at once (4 Dec 2026)

`tools/py/bbtools/rleaccel_rec.py` option `drainjump=True` (`--drain` on the command line, `j` in an `rleaccel_auto`
setting such as `2b:j`; `j` implies `g`). Off by default, so every recorded schedule replays unchanged.

## The question

Work item 5 of `notes/next-30-20261204.md`: add a "geometric drain" rule (x -> 2x + 3 while y -> y - x - c) for
`1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` and its three fatal-list siblings, in the hope of a big jump in depth.

## What the runs show

With order splits on (option `g`, `order-splits.md`), each geometric-drain cycle is already one rule, taken one cycle
at a time. `drain-jumps-runlengths.tsv` counts how often the same order rule is applied back to back (66 holdouts:
the 63 where order rules fire plus the siblings, 30 s each at the setting of `order-splits.tsv`):

- **The four targets: no gain is possible.** The same rule runs on average 2.0 cycles in a row (at most 17), and
  order-rule cycles are only 3 to 8 % of the macro steps. Their cycle is the doubling map s -> 2s mod L of
  `lean/Doubling.lean`, which wraps about every other step, so there is no long drain to jump. (They are already run
  much deeper by the doubling map itself: `tools/c/doubling_phases.c`, 10^11 phases, about 4*10^30 steps.)
- **About 20 other holdouts apply one order rule hundreds to hundreds of thousands of times in a row**, and those
  cycles take 80 to 99.9 % of their macro steps. The rules are of two kinds: additive cycles that order splits had
  made one-cycle-at-a-time only because a condition (such as x >= 4 when the minimum was 3) was decided by the run,
  and true geometric drains (x -> x - y - 4, y -> 2y + 5) on lengths of thousands of digits.

## What changed

An order rule maps its lengths, in the coordinates w = (x - r) / md of its residue classes, by w -> G w + g. When the
homogeneous matrix Gt = [[G, g], [0, 1]] satisfies (Gt - I)^2 (Gt - 2I) = 0 (checked exactly; additive cycles and
doubling drains both do), every linear function of the lengths after j cycles is A*2^j + B*j + C, which is linear,
convex or concave in j. So:

- the number of cycles k is the first j at which any condition of the rule fails (its order conditions, the minimums,
  each new length >= 1), found exactly by bisection on the monotone pieces;
- the new lengths are A*2^k + B*k + C;
- the steps sum_{j<k} P(x_j) are a sum of terms q^j j^e (q a power of 2), each in closed form (Faulhaber for q = 1,
  q^k R(k) - R(0) with q R(j+1) - R(j) = j^e otherwise).

The rule must keep its residue classes by itself (each new constant is r_v mod md_v and each coefficient a multiple
of md_v), so the k cycles are k valid applications of the proved rule. A jump is cut so that no length passes
`bitcap` bits. Rules that do not fit fall back to one cycle at a time.

## Checks

- `drain_check = True` redoes every jump one cycle at a time (all conditions, lengths and steps): no mismatch on the
  24 holdouts with long runs, 20 s each.
- `tools/tests/test_rleaccel_rec.py`: `test_drain_jump_against_direct` (five holdouts, tape, state and steps against
  direct runs after the first drain jumps and at the end, every jump also redone cycle by cycle),
  `test_drain_jump_off_by_default`, `test_first_neg_and_geo_sum` (against brute force).
  `tools/tests/test_rleaccel_auto.py`: `j` labels and option variants.

## Depth gains

`drain-jumps.tsv`: 30 s per machine without and with drain jumps. Five holdouts go from about 10^1,100 to between
10^10,800 and 10^25,800; six additive ones from 10^13.5 to 10^48 (still below their existing claims at other
settings); one from 10^17.2 to 10^26.4. Machines with no jumps are unchanged (the differences there are timing noise).
On the four doubling-map targets the extra bookkeeping costs about half an order of magnitude, so `auto` tries `j`
as one more option variant rather than turning it on everywhere.

## Records

Seven 120 s runs beat their machine's accelerated-run claim; each was replayed from its schedule to the same macro
step with the same step count (digits and SHA-256), and `accel_runs.json` takes them:

| machine | before | now | schedule |
|---|---|---|---|
| `1RB0LF_1LC0LD_1RD1LB_---1RE_0RA1RE_1LA0LE` | 10^1,788 | 10^48,250 | `2:j@0` |
| `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE` | 10^1,516 (region memo 10^3,084) | 10^30,105 | `2b:j@0` |
| `1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE` | 10^1,700 | 10^30,050 | `2:j@0` |
| `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA` | 10^1,615 (region memo 10^3,287) | 10^29,359 | `2b:j@0` |
| `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD` | 10^1,214 | 10^22,434 | `2b:j@0` |
| `1RB0RC_0LC0LE_1RA0RD_1LB1RF_1LC1LB_0RA---` | 10^18.8 | 10^26.4 | `8b3:j@0` |
| `1RB0RD_1RC0RA_0LA0LE_1LC1RF_1LA1LC_0RB---` | 10^18.1 | 10^25.3 | `8b3:j@0` |

None of these runs halts or finds a rule that repeats forever. Three of the seven are decided elsewhere (never halt);
the deeper bounds matter for the open ones, `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE`,
`1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA`, `1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE` and
`1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`.
