# 1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB

bbchallenge id 132148. One of the six-state holdouts whose halting from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RF |
| B | 1LC | --- |
| C | 1LE | 1RD |
| D | 1RA | 0RC |
| E | 0LF | 0LA |
| F | 0LD | 0RB |

## What it does: a two-counter map at the left end

Each time the head turns at the left end, in state A two cells left of the tape or in state D three cells left of
it, the tape is

    1^n (01)^k 111        or, with k = 0,       1^n        (everything else blank)

Write these left-end states A(n, k) and D(n, k). From blank tape the first one is D(3, 0), after 11 steps. The
next left-end state is given by this map (`py/emap.py`; "other" means the other letter):

| state | condition | next |
|---|---|---|
| A(n, 0), D(n, 0) | n even | other(n + 3, 0) |
| A(n, 0) | n odd | D(1, (n+1)/2) |
| D(n, 0) | n odd | D(3, (n+1)/2) |
| s(n, k), n even | k >= 2 | other(n + 4, k - 1) &nbsp; (*drain*) |
| | k = 1 | other(n + 7, 0) |
| s(n, k), n odd | 2k > n + 5 | D(2n + 7, k - (n+5)/2) resp. A(2n + 6, k - (n+5)/2) &nbsp; (*doubling*) |
| | 2k = n + 5 | D(2n + 10, 0) resp. A(2n + 9, 0) |
| | 2 <= k, 2k < n + 5 | other(n - 2k + 6, 2k) &nbsp; (*failed doubling*) |
| | k = 1 | **halt** |

In words: an all-ones tape of odd length is turned into a short block of ones and a long block of `01`s
(*conversion*). While n is odd the machine tries to *double* the ones, paying (n+5)/2 pairs `01` for it; when it
cannot pay, it gives the ones back and doubles the `01` block instead, changing side, until it can pay. A doubling
in A leaves n even, and then the *drain* turns each `01` into four 1s until the tape is all ones again. D(N, 0) is
what the earlier notes called the start of an epoch (`1 A>0 0 1^N` one step later): from blank tape

    N = 3, 124, 583, 2143, 8167, 34679, 125063, 329599, 958615, 1213191, 2231495, 8601719, ...

For example D(3,0) -> D(3,2) -> A(5,4) -> D(3,8) -> D(13,4) -> A(11,8) -> A(31,0) -> D(1,16) -> D(9,13) -> D(25,6)
-> A(19,12) -> A(47,0) -> D(1,24) -> ... -> D(124,0). N grows by a factor 2.3 per epoch on average, the step count
goes like N^2, and the tape grows to the left like the square root of the step count; the right end only moves by a
few cells.

The map is **proved in Lean** (`lean/Map.lean`, kernel: `map_step`, from the rows in `lean/MapRules.lean`, see
Status). Before that it was found and checked numerically: `py/leftcheck.py` runs the plain machine from built tapes
and compares: all 7,000 states with n < 70 and k < 50, 300 random states with n up to 400 and k up to 300, the first 170
left-end states of the blank-tape run, and every epoch N = 1..150 to its end. The epoch values the map gives also
agree with all 126 epochs of the independent accelerated run to 10^100 steps (`py/run.py`).

## The recursion in rule form

Exact tapes, then one rule per case of `emap` with the exact number of machine steps, as the bbchallenge wiki
writes Antihydra's (for k = 0 the tape is 1^n alone):

    A(n, k) := 0^∞ A> 0 0 1^n (01)^k 111 0^∞
    D(n, k) := 0^∞ D> 0 0 0 1^n (01)^k 111 0^∞

    0^∞ A> 0^∞   --11-->                      D(3, 0)                               blank_11
    s(n, 0)      --3n + 11-->                 other(n + 3, 0)         n even        rA0, rD0
    s(n, k)      --3n + 11-->                 other(n + 4, k − 1)     n even, k ≥ 2 rA2, rD2
    s(n, 1)      --3n + 11-->                 other(n + 7, 0)         n even        rA1, rD1
    A(n, 0)      --3n + 23-->                 D(1, (n + 1)/2)         n odd         rcA
    D(n, 0)      --3n + 28-->                 D(3, (n + 1)/2)         n odd         rcD
    A(n, k)      --(3n² + 24n + 47)/2-->      A(2n + 6, k − (n + 5)/2)   n odd, 2k > n + 5
    D(n, k)      --(3n² + 24n + 61)/2-->      D(2n + 7, k − (n + 5)/2)   n odd, 2k > n + 5
    A(n, k)      --(3n² + 24n + 47)/2-->      A(2n + 9, 0)               n odd, 2k = n + 5
    D(n, k)      --(3n² + 24n + 61)/2-->      D(2n + 10, 0)              n odd, 2k = n + 5
    s(n, k)      --6k² + 3n + 36-->           other(n − 2k + 6, 2k)      n odd, 2 ≤ k, 2k < n + 5
    A(n, 1)      --n + 8-->                   HALT                    n odd         hA (2j + 8), then B reads 1
    D(n, 1)      --n + 9-->                   HALT                    n odd         hD (2j + 9), then B reads 1

The rules are `emap` of `lean/Map.lean`, proved (`map_step`), with the halts-iff (`halts_iff`). Rows with a theorem
name have their step count stated in Lean (`lean/Map.lean`, n = 2j or 2j + 1; `hA`, `hD` in `lean/MapRules.lean`,
plus the halting transition). The doubling rows go through the loop `qloop`, proved by induction without a count
(its pieces have counts: entry 2a + 20, turn 6m + 10, exits `oA2`, `fA`, ...), so their totals are checked against
direct simulation, not stated in Lean. `py/leftcheck.py rules`: all 9,600 states with n < 80, k < 60, both letters
(80 halting), target and steps; all 1,678 left-end states of the first 10^7 steps from blank tape at the predicted
step. Example: D(7, 20) → D(21, 14) (188) → D(49, 1) (944) → halt (58): 1,190 steps, as in direct simulation.

## Does it halt?

The only halt is B reading 1. In terms of the map, the halting row is **A(n, 1) and D(n, 1) with n odd**: from
those (and only those) left-end states the machine stops before the next turn at the left end (`hA`, `hD` in
`lean/MapRules.lean`; the stop is a sweep like `halt_even` in `lean/Rules.lean`). Proved in Lean (`lean/Map.lean`,
`halts_iff` and `halts_iff_state`):

**the machine halts from blank tape iff the orbit of the map from D(3, 0) reaches a state A(n, 1) or D(n, 1) with
n odd.**

Which states lead into that row is read off the map (not in Lean): a doubling in A makes n even, a failed doubling
makes k even (and at least 4), a drain keeps n even, and a conversion gives k = 1 only from A(1, 0) or D(1, 0), which
the map never produces (all-ones states have n >= 3 after a step). So the only way in is a doubling in D that leaves
exactly one pair, D(n, k) -> D(2n + 7, 1) with n odd and 2k = n + 7: along the orbit from D(3, 0) the condition above
is the same as *reaching D(n, k) with n odd and 2k = n + 7*. The two descriptions in earlier notes ("n odd, k = 1"
and "D(n, k), n odd, 2k = n + 7") are the halting row and the state one step before it. A plain simulation
confirms both, independently of `py/leftcheck.py`: on all 2,400 states with n < 40, k < 30 and both letters the
next left-end state or the halt agrees with `py/emap.py`, every A(n, 1) and D(n, 1) with n odd halts, and every
D(n, (n+7)/2) goes to D(2n + 7, 1). This also explains the halting epochs: N = 1, 4, 6, 9, 18, 26, 27, 48, 65, 106,
110, 123, 128, 143, ... are the N whose orbit from D(N, 0) meets 2k = n + 7 in D before the next epoch; e.g. N = 26:
D(26,0) -> A(29,0) -> D(1,15) -> D(9,12) -> D(25,5) -> A(21,10) -> D(7,20) -> D(21,14) -> D(49,1) -> halt.

From blank tape the map has been iterated for **8,598 epochs without a halt** (`py/orbit.py 280`, 9.1·10^7 map
steps, a run of drain steps counted as one): the last epoch value N has 10,317 bits, so the machine has run more than
10^3,100 steps (an epoch takes more than N steps; about N^2, so really about 10^6,200). The accelerated run of the
machine itself covers the first 414 epochs (10^300 steps).

**Heuristic.** Each doubling stage in D ends with a remainder k - (n+5)/2 that is some number between 0 and about
n/2, and a halt needs it to be exactly 1. If the remainders behave like random numbers the chance is about 2/n per
stage, and n grows geometrically along the orbit, so the expected number of future halts is a geometric series
dominated by the current term: around 2^-10,000 now. The machine almost certainly does not halt; a proof would have
to control exact remainders of an exponentially growing orbit of a Collatz-like map.

## For later

Stopped at: the reduction is proved in Lean (`lean/Map.lean`, kernel): `HaltsFromBlank <-> ∃ i, orbit i = none`,
where `orbit` iterates the left-end map `emap` from D(3, 0) and `none` is the halting row (n odd, k = 1). What is
left is the question itself, an orbit of a Collatz-like map. Possible next steps: prove in Lean the remark above that
the halting row is entered only from D(n, (n+7)/2) (a statement about `emap` alone); a faster certified evaluator of
`emap` (with the drain runs jumped, as `py/emap.py` `jump`) to push the no-halt bound of the orbit into Lean by
`native_decide`; or a structural invariant of the epochs.

## Files

- `py/emap.py`: the left-end map (`step`, and `jump`, which does a run of drain steps at once).
- `py/leftcheck.py`: the map against the plain machine (grid of states, random states, the blank-tape run, epochs).
- `py/orbit.py`: iterates the map from blank tape for a given number of seconds; `orbit.py epochs K` prints the
  first K epoch values.
- `lean/Rules.lean` (generated by `py/rules.py`): `drain`, `halt_even` with `halt_even_stop`, `pass_odd`.
- `lean/MapRules.lean` (generated by `py/maprules.py`): every row of the left-end map and one turn `qstep` of the
  doubling loop, as theorems for all counts.
- `lean/Map.lean` (hand-written): the rows restated on left-end states, the doubling loop by induction (`qloop`),
  the map `emap` and `map_step`, 11 steps from blank tape to D(3, 0) (`blank_11`), and `halts_iff`,
  `halts_iff_state`.
- `py/turnacc.py`: the accelerator of the machine itself. It samples at every *turn* of the head, re-tokenises the
  tape with the words `1`, `01`, `10`, and when samples with the same shape have counts in arithmetic progression
  and step counts whose increments are a polynomial in the cycle index (degree up to 4), applies the cycle many
  times at once. It is an extrapolation; `python3 py/run.py check 3e8` compares every accelerated sample with the
  plain run-length simulator `py/rlsim.py` (8,828 samples, all equal).
- `py/run.py`: the run from blank tape with that accelerator, printing every epoch start (steps, N).
- `py/epoch.py`: the epoch map f(N) from a built tape with the accelerator, `scan` for the halting N.

## Status

Open. Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by
the kernel, in 10,000,000 by `native_decide`. Lean (`lean/Rules.lean`, kernel): the drain, how a halt happens. Lean (`lean/MapRules.lean`, kernel, 21 theorems from `py/maprules.py`): every row of the left-end map and one turn `qstep` of the doubling loop, for all counts. Lean (`lean/Map.lean`, kernel): the doubling loop by induction, the rows glued into the left-end map `emap` (`map_step`), blank tape reaches D(3, 0) in 11 steps, and the reduction `halts_iff`: the machine halts from blank tape iff the orbit of D(3, 0) under `emap` reaches the halting row A(n, 1), D(n, 1) with n odd.
C (`tools/c/triage.c`): no halt in 1,000,000,000 steps. Python: no halt in 10^300 steps of the machine
(`py/run.py`, extrapolated cycles, checked against plain simulation up to 3·10^8), and in 8,598 epochs of the
left-end map (`py/orbit.py`, more than 10^3,100 steps; the map is the one proved in `lean/Map.lean`, the
iteration itself is Python).

## The map in leaps (27 December 2026)

`lean/Leap.lean` (kernel):

* **The one way in** (`halts_iff_seven`): the machine halts iff the orbit of D(3, 0) reaches D(n, k) with n odd and
  2k = n + 7. This settles the remark in "Does it halt?" that was read off the map.
* **What an epoch does.** Let W = n + 2k and x = n/W. While n is odd, a step changes W by at most 6 (`weight`) and takes
  x to 2x mod 1, up to that small drift. So the epoch reads the binary digits of x: 0 is a doubling, 1 a failed doubling,
  which changes the state; a 0 read in A ends the epoch (n becomes even and the drain follows). An epoch starts at
  D(3, k) or D(1, k), with x close to 0, so nearly all its steps are one run of doublings in D.
* **Leaps.** That run has a closed form (`dbl`: i doublings take D(2h − 7, k) to D(2·2^i h − 7, k + h + i − 2^i h)), and
  so has a run of drains (`drains`). `leap` does each in one go; about 19 leaps make an epoch, where `c/emap.c` needs
  about 49,000 steps. `halts_iff_leap`: the machine halts iff the orbit under `leap` ends.
* `drain_long`: draining j pairs takes at least 6 j² steps.

`lean/LeapLong.lean` (`lean/check_long.sh`, `native_decide`, 5 minutes): 7,000,003 leaps, more than 375,000 epochs, so
**no halt in the first 10^269,000 steps**. The leaps give the same epoch values as `py/orbit.py` (first 13 compared) and
the same bit length after 40,000 epochs as `c/emap.c`.

**Many epochs at once: no halt in the first 10^50,000,000 steps (27 December 2026, `lean/Walk.lean`, `lean/WalkRun.lean`).** With h = (n + 7)/2 and
W = h + k the steps of the map with n odd are linear and lose no digits: a doubling takes (h, W) to (2h, W + 1), a failed one to (2h - W + 3, W + 3).
The parity of W flips at every step, so no step has to read a last digit, and the leading digits of h, W and of a power of two decide which way the map
goes. `tools/lean/TM/ScaleWalk.lean` makes many such steps at once. `native_decide` with compiled code, 18 minutes (`lean/check_walk.sh`).

**No halt in the first 10^5082 steps by Lean's kernel alone (27 December 2026).** The kernel runs 131,074 leaps of the map from (D, 3, 0) (`kleap` is `leap` written for the kernel). About 1.5 minutes, 2 GB. (`long_run`, `lean/LongKernel.lean`)

## Few solid blocks lead to a halt (27 December 2026)

**Lean (`few`, `lean/Few.lean`, kernel).** Start at the left end of a solid block 1^N with N odd, in A or in D. For all m and R: of the odd N with
N + 4 < 2^m, fewer than **(3(m + 3R) + 1)^(R + 1)** halt within R + 1 rounds, in each of the two states. A round is a row of doublings from D
and the one turn after it: a failed doubling, or the end of the epoch with its drain and conversion. From every other odd N the machine makes at
least R steps (`runs`). For example, m = 450,000 is about the size of the block at the end of the longest run (447,000 bits). Of the odd lengths below
2^450,000, fewer than one in 10^11,000 halts within 20,001 rounds, which is more than 5,000 epochs at the rate of the real run (3.5 rounds an
epoch, computed).

**Why.** Compare two starts with the same history: the same turns in the same order, and the same parity of the drain at the end of each epoch.
The shorter one always has the smaller k and an n at least as large (`lt_turn`):

* a doubling takes (n, k) to (2n + 7, k − (n + 5)/2),
* a failed doubling takes it to (n + 6 − 2k, 2k),
* the end of an epoch takes it to (1 or 3, 2k), or from D to (1, 2k + 2).

A halt needs k = 1, so the two cannot both halt (`lt_halt`). There are therefore at most as many halting lengths as histories. Below the size
2^m a row of doublings is shorter than m, since each one doubles n (`run_lt`). This leaves fewer than 3m + 1 choices for a round, and a round
makes the size at most 8 times larger (`walk`). The walk is in
`tools/lean/TM/PairWalk.lean`, shared with 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD, which makes the same walk, and the counting itself in
`tools/lean/TM/History.lean`.

**Counts** (`py/few.py`). Halting odd N in [2^j, 2^(j+1)) for j = 2, …, 14, each followed until it is 2^30 times larger: from A 1, 1, 3, 1, 2,
5, 6, 6, 13, 9, 8, 11, 5, from D 0, 1, 1, 0, 2, 5, 5, 5, 15, 11, 10, 16, 5. The last range has 8,192 odd lengths. The script also checks the
turns against the left-end map (all odd n < 200, k < 200) and that no two halting starts have the same history (N < 2^17, up to 6 rounds).

This counts lengths. It does not say anything about the one block of the real run, so the machine stays open.

## Long orbit run (16 November 2026)

`c/emap.c` iterates `emap` of `lean/Map.lean` from D(3, 0) with GMP integers, case by case, with a run of drain
steps done at once as in `py/emap.py` `jump` (its first 1,500 epoch values equal those of `py/orbit.py`). **40,000
epochs** (the earlier run had 8,598), 1.95·10^9 jump steps, about 25 minutes on one core: the orbit never meets the
halting row (n odd, k = 1). The 40,000th epoch value N has 47,748 bits, so the machine has run more than 10^14,000
steps (about N^2, i.e. 10^28,700). Computed (trusted), not in Lean.

    gcc -O2 -o emap c/emap.c -l:libgmp.so.10 && ./emap 40000 500 emap.ck

## Pages

- [`pages/holdouts/1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB/explainer.html`](../../pages/holdouts/1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB/explainer.html)
- [`pages/holdouts/1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB/proof-status.html`](../../pages/holdouts/1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB/lean/check.sh
python3 holdouts/1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB/py/run.py check 3e8
python3 holdouts/1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB/py/run.py 1e100
python3 holdouts/1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB/py/epoch.py scan 1 3000
python3 holdouts/1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB/py/leftcheck.py
python3 holdouts/1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB/py/leftcheck.py rules    # the rule table and its step counts against direct simulation
python3 holdouts/1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB/py/orbit.py 60
holdouts/1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB/lean/check_walk.sh    # 10^50,000,000 steps, 18 minutes
python3 holdouts/1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB/py/few.py    # halting lengths against the bound of lean/Few.lean, 6 s
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`](../1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD/README.md): rename A→F, B→A, C→B, D→E, E→C, F→D and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->
