# 1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD

bbchallenge id 89641, a BB(6) holdout (group G06). Family: **5/2 Collatz-like counter feeding a carry chain**.
Open; it halts only if a carry ever runs through a tail of digits that grows by about one digit every three epochs.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LB |
| B | 1LC | 1LA |
| C | 1RD | 0LB |
| D | 1RA | 1RE |
| E | 1RF | 0RD |
| F | --- | 1RD |

## What it does

Everything happens left of the start. Write `a = 01`. An **epoch** starts at

    0^inf 1 B> 1 01 0101 1^5 a^Y T          T = 1^(5d1) a^e1 1^(5d2) a^e2 ... 1^4 a

a counter of `Y` a's and a tail `T` of digits `(d, e) = 1^(5d) a^e`, ending in the fixed word `1^4 a`. The first epoch
starts after 495 steps with `Y = 5`, `T = (1,8)`.

**Rounds.** Between the left end and the counter there is a block of `X` ones (0 at the start of the epoch) and a
marker `0101` or `01`. With `c0 j Y R = 0^inf 1 B> 1 01 (1^10)^j 0101 1^5 a^Y R`:

* `round_a`: `c0 j Y R` -> `0^inf 1 B> 1 01 (1^10)^j 1^5 01 1^5 a^Y R` in 30j+19 steps;
* `round_b`: `0^inf 1 B> 1 01 (1^10)^j 1^5 01 1^5 a^(Y+2) R` -> `c0 (j+1) Y R` in 30j+51 steps;
* `epoch` (Epoch.lean, induction): `c0 j (Y+2k) R` reaches `c0 (j+k) Y R`.

Each round the head runs right through the block (`D> 11 -> 10 D>`), zigzags back turning the a's into ones, adds
five ones; every second round two a's of the counter are used. At the end of the counter the block holds
`X = 5Y+5` (Y even) or `5Y` (Y odd) ones, i.e. `X = 10j+5` with `j = floor(Y/2)`. An epoch costs about 3.75 Y^2
steps, which gives the square-root growth of the left side.

**Reset.** Then one sweep (states D/E) turns the `X` ones back into a's and runs into the tail: it passes a digit
exactly when its block of ones is odd and it has one a (`D> 1 0 1 -> 1 1 1 D>`), and otherwise turns back and
rewrites the front digits. The next epoch has

    Y' = 5 floor(Y/2) + c,   c in {0, 5, 10},   T' = F(T*)

where `T* = (1+d1, e1), (d2, e2), ...` for even Y (the counter's `1^5` merges into the first digit) and
`T* = (1,1), T` for odd Y, and `F` depends only on the front of `T*` (not on j). Proved shapes (Rules.lean, for all
j, k, e and tapes R; the reset starts at `0^inf 1 B> 1 01 (11)^(5j+7) 1 01 T*`):

| T* starts with | becomes | c | theorem |
|---|---|---|---|
| (2k+2, e+1) | (2k+3, e) | 0 | `reset_even` |
| (3, e+3) | (1,4) (1, e+1) | 5 | `reset_odd3` |
| (1,1) (1, e+3) | (2,2) (1, e+1) | 0 | `carry_one` |
| (1,1) (3, e+3) | (2,7) (1, e+1) | 0 | `carry_three` |

Other shapes seen (computed): `(d odd, e)` with even Y -> `(d+2, e-1)`; `(2i+1, e>=2)` -> `(1, 5i-1) (1, e-2)` with
c = 5; `(odd d, 1) (d2, e2)` passes the carry into the next digit, and so on. `py/epochs.py` computes F by running
the reset on the machine itself; `py/zonemap.py` computes the whole epoch from the tail alone (next section).

## The reset for every tail, and the reduction (27 December 2026)

`lean/Reset.lean` (kernel). When the counter runs out the tape is `0^inf 110111 (10)^N`, then `D>`, then
`111 0 1 1^5 (01)^(Y mod 2) T`, with `N = 5 floor(Y/2) + 1` (`to_wall`). The run that follows is a run of the machine on the
right of the wall `(10)^N` alone (`rrun`), with two exits:

* in state B on a 1: the head crosses the wall, turns at the left end and is back in state D, with two more a's in the
  wall (`exit_b`);
* in state C on `11`: the next epoch starts, with the counter at `N - 1` (`exit_c`).

`safe`: there is no other exit, for any tail. The left words fall into six classes, and an invariant of 72 situations
(class, state, next three cells) is closed. So an epoch is a map

    emap (Y, T) = (5 floor(Y/2) + c, T'),   c and T' depend only on T and on Y mod 2,

and `halts_iff`: the machine halts from blank tape iff `emap` reaches a halt from `(5, 1^5 (01)^8 1^4 01)`.
`halts_iff_iter` says the same from every Y >= 2 and every finite tail.

* **Far runs.** k epochs see only `Y mod 2^k`: `Y + 2^k a` gives `Y' + 5^k a` and the same tail (`iter_shift`). So
  `lean/EpochFast.lean` makes epochs by halving. `lean/EpochLong.lean` (native_decide): 2^24 epochs without a halt, and the
  epoch after them takes at least `30 floor(Y/2)^2 > 10^13,352,000` steps.
* **Tails that halt.** `halts_ones`: the tail `1^n` halts in one epoch when `n` has the parity of Y. `halts_T0`: with the real
  run's own first tail, the counters `512 + 1024 a` halt in their tenth epoch. Three more classes halt within 13 epochs:
  1024 mod 2^11, 622 mod 2^12 and 7058 mod 2^13 (`py/zonemap.py --residues 13`, computed).
* `py/zonemap.py` is the same map in Python. It equals `py/epochs.py` for 300 epochs.

## Status

Open. Halting needs the reset sweep to read `1 0 0` (F0 is the only halt and F is entered only from `D> 1 0`), which
happens only if the sweep passes every digit of the tail and arrives out of step at the right end.

* `py/epochs.py --check 14`: the epoch map agrees with the plain (accelerated, exact) run for the first 13 epochs,
  7.3e11 steps.
* `py/epochs.py 4000`: 4,000 epochs, no halt; Y has 1,593 decimal digits, the tail 1,311 digits, and no reset changed
  more than the first three digits.
* Choosing the parity of Y freely at each epoch, halting is reachable from the real start within 10 epochs (e.g. at
  tail `(1,1)(19,0) 1^4`). So a non-halting proof must use the actual parities.
* Heuristic: with fair-coin parities the carry depth has an exponential tail (depth >= 5 a few times in 5,000
  epochs) while the tail grows linearly, so a halt is astronomically unlikely. The parities come from
  `Y -> 5 floor(Y/2) + c`, a Mahler-type 5/2 sequence: proving anything about them looks out of reach.

## For later

* What is left is the sequence of parities of Y. The run on the right would have to pass the whole tail (about 7 cells
  longer after each epoch) for a halt.
* An invariant on the tail that a carry cannot cross for any parities is impossible (see above); a proof would need
  an argument about the 5/2 sequence.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD/lean/check.sh
holdouts/1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD/lean/check_long.sh     # 2 minutes, 4.3 GB
python3 holdouts/1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD/py/zonemap.py 1500
python3 holdouts/1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD/py/epochs.py --check 14
python3 holdouts/1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD/py/epochs.py 4000
```

Lean files: `lean/Machine.lean`, `lean/Blank.lean` (generated), `lean/Rules.lean` (`python3 lean/rules.py >
lean/Rules.lean`), `lean/Epoch.lean`, `lean/Reset.lean`, `lean/EpochFast.lean`, `lean/EpochRun.lean`,
`lean/EpochLong.lean` (`check_long.sh`).

**No halt in the first 10^1620 steps by Lean's kernel alone (27 December 2026).** The kernel runs 2,048 epochs of the map from (5, T0), by halving (`fast`). About 30 seconds, 6 GB. (`long_run`, `lean/LongKernel.lean`)

## Pages

- [`pages/holdouts/1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD/explainer.html`](../../pages/holdouts/1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD/explainer.html)
- [`pages/holdouts/1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD/proof-status.html`](../../pages/holdouts/1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD/proof-status.html)

## Where it can halt (24 December 2026)

`lean/Untouched.lean` (kernel, written by `tools/haltside/lean_cert.py`): `halt_untouched`, if the run from blank tape halts, the
head is then on a cell it has never visited, with untouched tape all the way to the right. How often the head reaches that end is in
[HALT_SIDE.md](../HALT_SIDE.md).
