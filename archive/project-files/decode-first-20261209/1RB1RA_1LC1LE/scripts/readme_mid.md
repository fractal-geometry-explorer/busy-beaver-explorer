## What it does (decoded 9 December 2026)

Between rare restructures the tape holds **two binary counters driven by one tick**, both written in four-cell
digits. At a *tick start* the head is in state A on a cell `W0` (a 1):

```
0^∞  11  [L: digits 0001 = 1, 0000 = 0, most significant on the left]  000111  A>1  [W: digits 1111 = 1, 1010 = 0, least significant first]  …
```

* `W` may also hold the word `<>` = `10111110`, which a carry passes unchanged (it carries no value), and *inner
  counters* `<1^s>` followed by `s` digits, which a carry also passes unchanged (the head cycles the inner counter
  through all its values on the way, so crossing it costs about `68·2^s` steps).
* **One tick** adds one to `W` (A runs right over the ones and the obstacles, turns the first zero digit `1010` into
  `1111`, and a D/C sweep runs back turning the ones into zeros), then adds one to `L` (the carry moves left one
  digit per 14 steps; an E sweep clears the ones it leaves), and returns to `W0` in state A. Cost:
  `42 + 18·(carry length in L) + 8·(carry length in W) + 34·(obstacles crossed)` steps.
* **`L` overflows** when it is all ones (`j − 1` digits): the carry runs to the left end, the tape passes the
  configuration `C>0 1 0 1^(4j+1) 0 W` that earlier notes called "the overflow", and `L` comes back as `j` zero
  digits. So period `j` has `2^(j−1)` ticks: the gap doubles and the left block grows by four cells.
* So in period `j` the long counter `W` gains exactly `2^(j−1)`. The "change sweeping through the word" seen before
  is simply the highest digit of `W` that a carry reaches: digit `j − 1` in period `j`, one digit further per
  overflow (blocks of 1s in the run-length picture are runs of one digits of `W`).

| rule | from | to | steps | Lean |
|---|---|---|---|---|
| W increment | `1^d (<>)… 0` (ones and obstacles, then a zero digit) | `0^d (<>)… 1` | `9 + 8·d + 34·t` from the first digit back to `W0` | `w_inc` |
| L increment | `… 0 1^c` | `… 1 0^c` | `32 + 18·c` from `W0` (state D) back to `W0` (state A) | `l_inc_succ`, `l_s0` |
| tick | `(L, W)` | `(L + 1, W + 1)` | `42 + 18·c + 8·d + 34·t` | `tick`, `tick2` |
| overflow tick | `L = 1^(j−1)` | `L = 0^j` (one digit longer), `W + 1` | `42 + 18·j + 8·d + 34·t` | `tick_overflow` |
| period (macro step) | right after an overflow: `L = 0^(j−1)`, `W = w` | right after the next: `L = 0^j`, `W = w + 2^(j−1)` | `2^(j−1)` ticks | `period` |

**Epochs and restructures.** An epoch lasts while `W` has room. When a carry runs off the last digit of `W`, it
reaches the end of the written tape (the word `<` and blank tape): the tail of `W` is rewritten shifted by one cell,
the following ticks find the shifted region and return in state D instead of C, the left part is rebuilt, and a new
epoch starts with a new `W0` further left, `L` back to no digits (left block `1^5`) and a longer `W`. The first
epoch starts at step 830; restructures were seen at steps 1,525, 4,520, 166,083, 1,354,998 (the epoch with `W0` at
cell −154, which ran to `j = 32`) and 150,892,497,180 (`W0` moves to cell −283). The epochs so far reached `j` = 3,
5, 11, 14, 32 before their restructure. During a restructure inner counters appear inside `W` (blocks `1^9`, `1^13`, `1^17`, … in the
run-length picture), so the structure is recursive.

**Long run (computed, `py/accel.py`).** The accelerated simulator continues through three more restructures:
at step 150,892,497,180 (`W0` moves to cell −283; this one is checked by direct simulation), at about
1.94395·10^15 (`W0` to −450) and at about 3.36186·10^23 (`W0` to −743). The epochs between them reached `j` = 47 and
`j` = 73. The run was stopped at 3.365·10^23 steps, in the epoch with `W0` = −743 at `j` = 63, without a halt; it
slows down there because carries into inner counters are simulated cell by cell. Restructures so far:

| restructure at step | new `W0` | `j` reached by the epoch before | checked |
|---|---|---|---|
| 1,525 | −31 | 3 | direct |
| 4,520 | −52 | 5 | direct |
| 166,083 | −97 | 11 | direct |
| 1,354,998 | −154 | 14 | direct |
| 150,892,497,180 | −283 | 32 | direct (113 checkpoints of `accel.py` to 1.577·10^11) |
| ≈ 1.94395·10^15 | −450 | 47 | `accel.py` only |
| ≈ 3.36186·10^23 | −743 | 73 | `accel.py` only |


## Halting

The machine halts only in state F reading a 1 (`step_none_iff`). F is entered only by `E0 → 1LF`, and E only by
`B1 → 1LE` or `E1 → 0RE`; an E sweep `E1 → 0RE` ends on a cell it has just cleared, so the halt needs the head in B on
a 1 with the two cells on its left reading `1 0`: the tape `1 0 B>1`. Every regular tick runs from one tick start to
the next (Lean, `tick`, `tick_overflow`), so **no halt is possible while both counters have room**; a halt can only
happen in a restructure (when the carry of `W` runs off its end), in an inner counter, or in a part of the tape the
tick picture does not cover. Which word the restructure writes, and whether some restructure can produce `1 0 B>1`,
is not decoded: the restructures seen so far were simulated cell by cell and did not halt.

**No near miss.** In the first 1.6·10^11 steps (`c/near.c`), five restructures included, the head is in state B on a
1 NB1_PLACEHOLDER times, and the cell on its left is a 1 every time: not even the weaker word `0 B>1` occurs. A
halt is therefore not a matter of luck per restructure; it looks excluded by a local invariant (B on a 1 always has a
1 on its left) that nobody has proved yet.

## What is established

**Proved in Lean, kernel only.**

* `lean/Blank.lean`: the halting configurations (`step_none_iff`); no halt in 10,000 steps (`blank_runs_kernel`).
* `lean/Macro.lean`: the increment of `W` over any list of one digits and obstacles (`w_inc`); the increment of `L`
  with any number of trailing ones (`l_inc_succ`); one tick for every pair of counters with a zero digit each
  (`tick`), with its exact step count; the overflow tick (`tick_overflow`). Finite segments by `rfl`, repeated words by
  `cross_l` / `cross_r`.
* `lean/Period.lean`: the counters as numbers: `tick2` (one tick is `L + 1`, `W + 1`, in
  `42 + 18·(trailing ones of L) + wc W` steps), `ticks` (any number of ticks while both have a zero digit) and
  **`period`**: from the tick start right after an overflow with `L = 0^n` and any `W` with room
  (`valW W + 2^n < 2^(digits of W)`) the machine reaches the tick start right after the next overflow, `L = 0^(n+1)`,
  and `W` has gained exactly `2^n`.

**Proved in Lean with `native_decide`**: no halt in 10^7 steps (`blank_runs_native`).

**Computed.** No halt in 10^11 steps (`tools/c/tmrun.c`). The accelerated simulator `py/accel.py` (cell-by-cell
simulation, except that runs of regular ticks are applied with binary arithmetic and the cost of `tick2`) agrees
exactly (whole tape, head, state) with direct simulation (`c/snaps.c`) at 113 checkpoints up to step
157,688,608,909, through the restructure at 1.509·10^11.

**Heuristic.** A halt looks unlikely: no tick can halt (Lean), and the run never comes near the halting word
(above). Halting odds: route *proof*, outlook *probably not* (`status.json`).

**Open.** The restructure: what word `W` it writes and how long the next epoch is, as a rule; whether some
restructure halts. Beyond the checked range the accelerated run is computed but not cross-checked.

## For later

* Decode the restructure as a map on (`W`, `j`): it starts when the carry of `W` runs off its end and seems to
  replay the same tick machinery on nested counters (inner `L` counters appear inside `W`).
* Memoise the inner counters (`<1^s>` regions) in `py/accel.py` by their cell words to run through more
  restructures quickly, and count near misses of the halting word `1 0 B>1` there.

## Layout

| path | what it is |
|---|---|
| `lean/Machine.lean`, `lean/Blank.lean` | the machine, the halting configurations and bounded runs (generated) |
| `lean/Macro.lean` | the tick: `w_inc`, `l_inc_succ`, `tick`, `tick_overflow` (kernel) |
| `lean/Period.lean` | counters as numbers: `tick2`, `ticks`, `period` (kernel) |
| `py/segments.py` | finds and checks the finite segments used in `Macro.lean` |
| `py/accel.py` | exact accelerated simulator (regular ticks by arithmetic, the rest cell by cell) |
| `c/snaps.c` | direct simulation, whole tape at given steps (to check `accel.py`) |

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---/lean/check.sh
python3 holdouts/1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---/py/segments.py
python3 holdouts/1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---/py/accel.py 1.6e11 1e6 /tmp/dump.txt /tmp/acc.txt
gcc -O3 -o snaps holdouts/1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---/c/snaps.c && ./snaps $(awk '{print $2}' /tmp/acc.txt | head -40)
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB--- 100000000000 records 100000
```

