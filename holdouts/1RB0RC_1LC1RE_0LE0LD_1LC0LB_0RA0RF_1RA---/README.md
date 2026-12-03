# 1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---

bbchallenge id 4176. One of the six-state holdouts whose halting from blank tape is open. Family: **word counter on 1100 / 10 (right end)**, with the sibling [`1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---`](../1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---/README.md) (C and D swapped, two transitions differ).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RC |
| B | 1LC | 1RE |
| C | 0LE | 0LD |
| D | 1LC | 0LB |
| E | 0RA | 0RF |
| F | 1RA | --- |

## What it does

The tape grows mostly to the right, logarithmically: each new cell costs a roughly constant factor more time.

| rightmost cell | first reached at step |
|---|---|
| 50 | 1,089 |
| 100 | 15,405 |
| 150 | 131,443 |
| 200 | 2,803,197 |
| 300 | 1,182,697,357 |
| 350 | 16,667,114,039 |

359 cells after 18,417,187,404 steps (`tools/c/tmrun.c records`). Read in the words `a = 1100`, `b = 10` (`tools/c/tokrun.c`), the
tape is a word over a, b and single 1s (e.g. `a^6 b^14 a 1 b^2 a^3 1 b^4 a^5 b^2 ...`) followed by a regular tail
`(1 b^2)^n`; the front changes at every pass, the tail grows by a unit now and then.

**Halting.** F on 1 is the only halt and F is entered only from E on 1: the machine halts exactly at `E>1 1`. Not seen.

**Open:** the exact overflow rule (its shape is below), and whether `E>1 1` can occur at an overflow.

## The two counters

At every visit of the hub turn, E reading 0 at cell 143 at step 1.3·10^9 (the hub moves right by about ten cells per overflow), the tape reads as two binary counters back to back:

- **left counter**, lowest digit next to the hub: 4-cell digits `1001` (1) and `0101` (0), the lowest digit `10` (1) / `01` (0), in stretches separated by the 9-cell word `100110101` that borrows cross unchanged;
- **right counter**, lowest digit next to the hub: 5-cell digits `10101` (1) and `10100` (0), the lowest digit one cell (`1` is 1), with separator words such as `10010100`.

Each hub event takes 1 from the left counter and adds 1 to the right counter. Its cost is linear in what changes:
10 steps per left digit changed, 12 per right digit changed, 32 per left separator crossed, plus a constant. `tools/py/bbtools/cjump.py` learns these words and costs from the run (exact
rational fit, accepted only if it predicts every observed event, whole tape and step count) and then jumps whole
stretches of counting at once; it matched direct runs exactly at every check.

**Proved in Lean** (`lean/Counter.lean`, kernel, for every `k`, `j` and every tape beyond the cells shown, written by
`py/rules.py` from 4,000 sampled events):

- `borrow` (10k + 20 steps): `L 1001 (0101)^k 01 E> 0 0 0 R` -> `L 0101 (1001)^k 10 E> 0 0 1 R`, the left counter borrowing through `k` digits;
- `carry0` (12j + 22 steps): `L 1 0 E> 0 0 (11010)^j 1 1 0 1 0 0 R` -> `L 0 1 E> 0 (00101)^j 0 0 1 0 1 0 1 R`, the right counter carrying through `j` digits;
- `carry1` (12j + 106 steps): the same beyond a 30-cell stretch that holds a separator, the right counter carrying through `j` digits;
- `plain` (22 steps): `L 1 0 E> 0 0 1 1 0 1 0 0 R` -> `L 0 1 E> 0 0 0 1 0 1 0 1 R`, the most frequent short event.

**Overflows.** When the left counter runs out the hub moves and the counters are laid out again; the accelerator
then simulates directly until it can learn the new layout. The hub turn moves to a new cell at each overflow (table below).

**What an overflow does** (worked out on the first overflow, at step 110,106,824, and checked on the third and fifth):

- It is short: about 1,000 steps from the last counting event of the old layout to the first of the new one.
- The right counter is stored complemented: the digit words `10100` and `10101` read as 1 and 0 the other way round from the left counter's. Read that way it counts *up* while the left counts down, and left + right is the same at every event of a layout (checked over 400,000 events of the layout after step 3.5·10^7, and between the first and last events of the layouts after the first and third overflows).
- The hub moves right and the right counter now starts 2 to 4 digits further out, so it loses its lowest 2 to 4 digits: in the complemented reading it is halved that many times, rounded down (first overflow: 295,847 becomes 73,961 = ⌊295,847/4⌋; third: ⌊69,218,088/16⌋; fifth: ⌊2,166,374,980/8⌋).
- On the left, the cells just left of the old hub become the new lowest digits, the digits and separators of the old left counter keep their places, and the run of zero digits above its highest separator turns into ones. So the new left counter is close to 2^n (first overflow: 8,387,085 = 2^23 − 1,523, with 23 digits), and the next layout runs about 2^n counting events.

The exact rule for the new lowest digits and for how many right digits are dropped is still open; so is a symbolic proof of the overflow.

Overflows of the first 30-minute run (the counters as read at the last counting event; the right counter then has one more digit than the left; one row was read with a different hub and is left out). An earlier version of this table gave each step 10^8 too late: that was the time the accelerator waited before deciding the layout had ended.

| last counting event before the overflow (step) | left counter (digits) | right counter (digits) |
|---|---|---|
| 1.1011·10^8 | 18 | 19 |
| 1.1920·10^9 | 23 | 24 |
| 4.4633·10^9 | 26 | 27 |
| 1.5905·10^10 | 25 | 26 |
| 1.2791·10^11 | 31 | 32 |
| 6.0531·10^11 | 31 | 32 |
| 9.9267·10^12 | 38 | 39 |
| 3.9152·10^13 | 37 | 38 |
| 1.5808·10^14 | 39 | 40 |
| 1.4603·10^15 | – | – |
| 4.9618·10^15 | 46 | 47 |

**Accelerated halt hunt.** A 500-second run of the updated `tools/py/bbtools/cjump.py` (1 December 2026; exact step counts) reaches step 5,344,455,658,003,135,011,541,647,280 (5.34·10^27) with 971 cells visited and no halt. The old version stopped after the overflow at 4.96·10^15: there a fixed 17-cell stretch sits between the right counter's lowest digit and the rest of it, a layout its learner did not try. The update tries such a stretch when ordinary learning keeps failing, requires the counter to keep its digit words, and uses the model only after a jump of up to 65,536 events matches direct simulation exactly. Command: `python3 tools/py/bbtools/cjump.py 1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA--- 1e3000 500`.

## Status

Open.

- Lean (`lean/Blank.lean`): `step_none_iff`, no halt in 10,000 steps by the kernel, in 10,000,000 by `native_decide`.
- Lean, kernel (`lean/Counter.lean`): the borrow and carry rules of the two counters.
- C: no halt in 2·10^10 steps.
- Accelerated (`tools/py/bbtools/cjump.py`, trusted computation): no halt in 5.34·10^27 steps.

## Next steps

Pin down the overflow exactly (which cells become the new lowest left digits, how many right digits are dropped, and when the hub turn changes period), write it as a rule on the tape and prove it with `symtm` as for the counting rules; then the run becomes a map on (separator layout, left, right) that can be iterated without simulating, and the halting question becomes whether `E>1 1` can ever appear at an overflow.

## Pages

- [`pages/holdouts/1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---/explainer.html`](../../pages/holdouts/1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---/explainer.html)
- [`pages/holdouts/1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---/proof-status.html`](../../pages/holdouts/1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---/lean/check.sh
./tmrun 1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA--- 20000000000 records 1500
python3 tools/py/bbtools/cjump.py 1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA--- 1e3000 1800      # accelerated, 30 minutes
python3 holdouts/1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---/py/rules.py                        # writes lean/Counter.lean
```
