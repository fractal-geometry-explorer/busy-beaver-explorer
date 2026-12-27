# 1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA

bbchallenge id 174634, called a Hydra/Antihydra variant by mxdys (July 2024). **It halts iff an Antihydra-like
map — a number multiplied by about 3/2 each round, driving a counter up by 2 on even values and down by 1 on odd
ones — ever drives the counter below zero; this reduction is proved in Lean (kernel).** The counter has never gone
below 1 and is at 50,008 after 10⁵ rounds and above 268 million after 2²⁹ (Lean, 10^189,076,000 steps); a probability argument says it never returns.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RC |
| B | 1LC | 1LE |
| C | 1RA | 1RD |
| D | 0RF | 0RE |
| E | 1LA | 0LB |
| F | --- | 1RA |

## What it does

Every *round* starts with the head in state A on the blank cell at the left end of the tape. The tape is

    R n m  =  A> 0 11 (01)^n 0 11 (01)^m        (a number n, then a counter m)
    Z k    =  A> 0 11 (01)^k                    (the counter used up)

Within a round the head sweeps back and forth between the left end and the first `11`: each sweep removes two
copies of `01` right of the `11` and writes three copies left of it, so the `11` walks right through the number
while the number left of it grows by 3/2. When fewer than two copies are left, the round ends:

| round start | n even | n odd, m ≥ 1 | n odd, m = 0 |
|---|---|---|---|
| `R n m` | `R (3n/2 + 2) (m + 2)` | `R ((3n+7)/2) (m − 1)` | `Z ((3n+9)/2)` |

and `Z k` (no counter block) goes to `R ((3k+1)/2) 1` for odd `k` and **halts** for even `k` (the head runs off the
right end in state F, which has no transition on a blank). Writing `Z k` as `R (k − 1) (−1)`, the whole rule is
one line: **`n ↦ 3n/2 + 2` and `m ↦ m + 2` for even `n`, `n ↦ (3n + 7)/2` and `m ↦ m − 1` for odd `n`; the machine
halts when an odd `n` meets `m = −1`.** With `a = n + 4` the number follows `a ↦ 3a/2` (even) and `a ↦ 3(a + 1)/2`
(odd), the Antihydra map up to the odd branch's constant.

From blank tape the machine reaches `Z 1` (`n = 0`, `m = −1`) in 10 steps and the orbit is

    (0,−1) → (2,1) → (5,3) → (11,2) → (20,1) → (32,3) → (50,5) → (77,7) → (119,6) → (182,5) → (275,7) → …

The number `n` is written on the left part of the tape and grows by a factor 3/2 a round, while a round costs
about `n²` steps (a sweep crosses the number, and there are `n/2` sweeps): the left side of the tape grows like the
square root of the step count. The counter on the right moves by +2 or −1 a round, about +1/2 on average: the right
side grows like the logarithm of the step count. That is the exp/sqrt shape of the triage, mirrored.

## The recursion in rule form

As the bbchallenge wiki writes Antihydra's: exact tapes, then rules with exact step counts. A subscript m is the
counter block `0 11 (01)^m` on the right; no subscript, no counter.

    R(n, m)   := 0^inf A> 0 11 (01)^n 0 11 (01)^m 0^inf
    Z(k)      := 0^inf A> 0 11 (01)^k 0^inf
    X_m(k, j) := 0^inf C> (01)^k 0 11 (01)^j 0 11 (01)^m 0^inf

    0^inf A> 0^inf       --10-->                     Z(1)               blank_start
    R(n, m), Z(k)        --4-->                      X_m(1, n), X(1, k) entry
    X_m(k, j+2)          --4k + 22-->                X_m(k+3, j)        pass (also without the counter)
    X_m(k, 0)            --4k + 4m + 30-->           R(k+1, m+2)        endEven
    X_{m+1}(k, 1)        --8k + 46-->                R(k+4, m)          endOdd
    X_0(k, 1)            --8k + 46-->                Z(k+5)             endOdd0
    X(k, 1)              --4k + 26-->                R(k+1, 1)          zOdd
    X(k, 0)              --2k + 5-->                 HALT               zEven (2k + 4 steps to F on a 0, + the halting step)

    whole rounds (next):
    R(2p, m)             --6p² + 32p + 4m + 38-->    R(3p+2, m+2)
    R(2p+1, m+1)         --6p² + 44p + 58-->         R(3p+5, m)
    R(2p+1, 0)           --6p² + 44p + 58-->         Z(3p+6)
    Z(2p+1)              --6p² + 32p + 34-->         R(3p+2, 1)
    Z(2p)                --6p² + 26p + 11-->         HALT

The rule rows are `lean/Rules.lean` theorems with their exact step counts; the round theorems of `lean/Macro.lean`
and `halts_iff'` state reachability without counts, so the round rows' counts are sums not stated in Lean.
`py/exact.py` checks every row against direct simulation: 4,220 tapes, each run to its next configuration of the
families or to the halt, and the run from blank tape up to step 10^7 (2,982 configurations, 16 round starts, all at
the predicted steps). Example: R(9, 2) -> R(17, 1) -> R(29, 0) -> Z(48) -> halt in 330 + 794 + 1850 + 4091 = 7,065
steps, as direct simulation gives.

## Does it halt?

It halts iff the counter, which goes up by 2 for every even `n` and down by 1 for every odd `n`, ever gets below
zero, that is iff the odd values of the orbit ever outnumber twice the even ones (plus the start offset).

* **Proved (Lean, kernel only):** the whole reduction, `halts_iff'` in `lean/Reduction.lean`: the machine halts from
  blank tape iff the orbit of `next` from `Z 1` reaches `Z k` with `k` even. Behind it, `round` and `round_halt` in
  `lean/Macro.lean` (every round, for all `n`, `m`), built from 8 symbolic rules in `lean/Rules.lean` (generated by
  `lean/rules.py` with `tools/py/bbtools/symtm.py`) and an induction on the number of sweeps (`pass_run`).
  Axioms: `propext`, `Quot.sound`, `Classical.choice`.
* **Proved (Lean, kernel):** the first 10,000 rounds do not halt (`first_rounds`, `decide +kernel` on the map; `n`
  then has about 5,800 bits).
* **Proved (Lean, compiled evaluation):** the first 2²⁹ = 536,870,912 rounds do not halt, the counter is then at least
  268,000,000, and the next round takes the run past **10^189,076,000 steps** (`rounds_long`, `lean/check_long.sh`, 2
  minutes, 1 GB). This works because k rounds see only n mod 2^k and the counter: 2^k·b more in n at the start is 3^k·b
  more at the end (`go_shift`, kernel), so `fast` makes rounds by halving. The kernel does 2,048 rounds this way, past
  10⁷⁰⁰ steps (`no_halt_kernel`).
* **Computed:** 10⁵ rounds of the map (`py/orbit.py 1e5`): the counter is never below 1 (its lowest values are 1,
  at rounds 1 and 4) and stands at 50,008, with 49,997 odd rounds against 50,003 even ones. The first 19 round
  starts of a direct 10⁸-step simulation agree with the map (`py/orbit.py 1000 --check 1e8`), and the rule was
  checked against direct simulation for all `n < 40`, `m < 6`.
* **Heuristic:** if the parities of `n` behave like fair coin flips (as for Antihydra, Hydra and the Collatz map),
  the counter is a random walk with steps +2 and −1, drift +1/2, and the chance that it ever falls from `m` to −2 is
  `φ^(−(m+2))` with `φ = 1.618…` (`1/φ` is the root below one of `q³ − 2q + 1 = 0`, the chance of ever falling by one). From the counter's position
  after round 100 (50) that is about 10⁻¹¹, from 50,008 about 10⁻¹⁰⁴⁵⁰, and from 268 million, after 2²⁹ rounds, about 10^−56,000,000. Probviously non-halting, but a proof would
  need control of the parity sequence of an Antihydra-like orbit, which is out of reach of known methods.

## Files

- `lean/Rules.lean` (generated by `lean/rules.py`): the symbolic rules of a round, for all values of the counts.
- `lean/Macro.lean`: the sweeps by induction, `next`, `round`, `round_halt`.
- `lean/Reduction.lean`: the orbit from blank tape, `halts_iff`, `halts_iff'`, `first_rounds`.
- `lean/RoundsFast.lean`, `lean/RoundsNum.lean`, `lean/RoundsLong.lean`: many rounds at once, and the long run.
- **No halt in the first 10^46100 steps by Lean's kernel alone (27 December 2026).** The kernel runs 131,072 rounds of the map, by halving (`fast`). About 20 seconds, 3.5 GB. (`long_run`, `lean/LongKernel.lean`)
- `py/orbit.py`: the map, its long iteration, and the check against direct simulation.
- `py/exact.py`: the rule table with exact step counts against direct simulation.

## Status

Open (cryptid, Antihydra-like). The claims with what each rests on are in `status.json` and the proof-status page.

## How rarely the counter runs out (27 December 2026)

**Lean (`rare`, `lean/Rare.lean`, kernel).** Fix the counter m ≥ 0. For every k and every N ≥ 2: of any 2^k numbers n in a row
from N on, **at most a share (34/55)^(m + 2) halts within k machine steps**. The general theorem is `tools/lean/TM/WalkShare.lean`, shared by the five
open machines of this kind.

**Why.** The number n moves the counter +2 when n is even and −1 when n is odd. Over 2^k numbers in a row these remainders are exact dice for k rounds. Take a factor x
such that the average of x^(step) over one throw is at most 1. Then x^height cannot grow on average, so at most a share x^height ever comes
down to 0. Here the height is m + 2, since the halt comes two steps below 0, and the best x is 0.61803…, one over the golden ratio, the root of x³ + 1 = 2x, rounded up to 34/55.

**It is nearly exact.** The walk goes down by one at a time, so the long-run share is the best x to the power of the height. Counting
agrees ([`py/rare_count.py`](../1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA/py/rare_count.py) in the folder of Antihydra, for all five machines):

| height | share after 16 rounds, all 65,536 starts followed | after 200 rounds, from fair dice | proved bound |
|---|---|---|---|
| 1 | 0.6085 | 0.61803 | 0.61818 |
| 2 | 0.3632 | 0.38197 | 0.38215 |
| 5 | 0.0709 | 0.09017 | 0.09028 |

The counter is above 268,000,000 after the 2²⁹ rounds proved above. For a counter that high the share is below one in 10^55,900,000. This counts starting numbers. It does not say which kind the one number of the real run is, so the machine stays open.

## Pages

- [`pages/holdouts/1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA/explainer.html`](../../pages/holdouts/1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA/explainer.html)
- [`pages/holdouts/1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA/proof-status.html`](../../pages/holdouts/1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA/lean/check.sh   # about a minute
holdouts/1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA/lean/check_long.sh   # about 2 minutes, 1 GB
python3 holdouts/1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA/lean/rules.py | diff - holdouts/1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA/lean/Rules.lean
python3 holdouts/1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA/py/orbit.py 1e5          # about 30 s
python3 holdouts/1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA/py/exact.py             # the rule table and its step counts against direct simulation
```
