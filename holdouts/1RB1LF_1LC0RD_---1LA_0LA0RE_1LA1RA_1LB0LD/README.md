# 1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD

bbchallenge id 176107. One of the six-state holdouts whose halting from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LF |
| B | 1LC | 0RD |
| C | --- | 1LA |
| D | 0LA | 0RE |
| E | 1LA | 1RA |
| F | 1LB | 0LD |

## What it does

Family: **Collatz-like (4n/3) with a tail stack.**

The run is a sequence of *rounds*. At the start of each round the whole tape is

    D> 0 0 111 0 1^n T

the head at the left end in state D, a block of `n` ones and a short *tail* `T` (a word starting with 0) on the
right; blank on both sides. Blank tape reaches `n = 3`, `T` empty after 51 steps.

* **Sweeps.** After 60 steps the tape is `A> 0 11 0 11 0 1^(n+3) T`. Each sweep runs right to the block of ones,
  takes three ones from it and comes back: `A> 0 11 0 11 0 (1110)^k 1^(m+3) T` becomes
  `A> 0 11 0 11 0 (1110)^(k+1) 1^m T` in 10k + 45 steps (on the way right the blocks `1110` are written as `1100`,
  on the way back restored). The tape grows by one cell on the left per sweep: the left side grows like
  sqrt(steps).
* **End of round.** Write `n = c + 1 + 3t` with `c` in {0, 1, 2}. After the sweeps 1, 2 or 3 ones are left; the
  head turns each of the `t` counting blocks into four ones, works on the tail, and the next round starts with
  `n' = 4t + d` ones and a new tail `T'`, where `(d, T')` depends only on `(T, c)`. Only here does the tape reach
  one cell further right, once per round, and rounds grow by a factor of about (4/3)^2 in length: the right side
  grows like log(steps).

The tail map, for the tails the run visits most (`c = 0` and `c = 2` act the same for every tail seen):

| tail T | blocks of ones | c = 0 or 2 | c = 1 |
|---|---|---|---|
| (empty) | | 4t+11, empty | 4t+7, `011` |
| `011` | 2 | 4t+11, `011` | 4t+7, `010111` |
| `010111` | 1, 3 | 4t+19, empty | 4t+11, `01101` |
| `01101` | 2, 1 | 4t+23, empty | 4t+7, `0110111` |
| `0110111` | 2, 3 | 4t+11, `01101` | 4t+7, `0101111111` |
| `0101111111` | 1, 7 | 4t+27, empty | 4t+11, `01101011` |

So `n` is multiplied by about 4/3 each round (`n -> 4 floor((n-1)/3) + d`), and the tail is a small stack: a round
with `n ≡ 2 (mod 3)` pushes it one shape deeper, the other rounds keep it or pop it back. From blank tape:
n = 3, 11, 19, 35, 51, 83, 115, 163, 227, 307, 427, ... with tails empty, empty, 011, 011, 010111, empty, 011, ...

**Halting.** The sweeps and the common round ends never halt, but some deep tails do: the end of the round runs into
C reading 0. The nearest halting tail found (`py/roundmap.py graph`) has blocks of ones 2, 1, 1, 1, 2
(`0110101010 11`) with `c = 0` or `2`; it is 36 rounds from the empty tail, 29 of them pushes. Lean checks that the
round start with 57 ones and that tail halts (`halting_round`, and `roundMap_halt` for the map).

**The round map, for every tail (Lean).** After the sweeps the tape is `0 11 0 11 0 111 (0111)^t 0 1^c T`. Whatever
the tail, the head only crosses the long run of counting blocks *whole*, in one of six ways:

| state | direction | block before | block after |
|---|---|---|---|
| A | right | `0111` | `1001` |
| D | right | `1101` | `0110` |
| A | left | `1001` | `1101` |
| F | left | `0110` | `1111` |
| C | left | `1001` | `1111` |
| D | left | `0110` | `0111` |

So the round end is computed by a small simulator (`lean/Zone.lean`, `py/zonemap.py`) that keeps one counting block
on each side, steps cell by cell at the two ends and jumps over the `t - 2` blocks between by a shift rule. It never
looks at `t`, and gives the round map

    roundMap (n, T) = (4 (t - 2) + N, T')   with (N, T') computed from T and c alone,   or halt,   or stuck

(`stuck`: the head met the block in a way the six rules do not cover, or the fuel ran out; never seen). Lean proves
that the answer is what the machine does, for all `n >= 7` and every word `T` (`round_next`, `round_halt`), and the
reduction (`halts_iff`): **if the map never answers `stuck` along the orbit of `(11, empty)`, the machine halts
from blank tape iff the orbit reaches a halting round.** Unconditionally, a halting round in the orbit gives a halt
(`halts_of_orbit`) and an orbit that never ends gives a run that never halts (`not_halts_of_orbit`).

**Orbit.** 2^32 = 4,294,967,296 rounds of the map from blank tape (n then has about 5.4·10^8 digits) never reach a
halting tail, and the map always answers. 92 tails occur: empty and `011` in 78% of the rounds, each further level
about three times rarer; the deepest has six blocks of ones (2, 3, 3, 3, 3, 1), seen once. (The first 2·10^6 rounds,
with `py/zonemap.py`, meet 26 tails.)

*How (1 December 2026).* With m = n − 1 and c = m mod 3, a round is 3 m' = 4 m + e with e = 3(d − 1) − 4c fixed by
(T, c). So k rounds depend only on m mod 3^k, and 3^k m_k = 4^k m + B_k. [`c/r3orbit.c`](c/r3orbit.c) computes
(T_k, B_k) by divide and conquer on m mod 3^k (the base-3 version of the vampire family's `orbit.c`), from the table
of (T, c) → (d, T') that [`py/gentab.py`](py/gentab.py) writes with `zonemap.tail_map` (60,000 tails, 54 halting
entries). 2^30 rounds take 13 minutes on one core; the 2^32 run took 65 minutes as the checkpointed job
`1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD-r3orbit`, keeping only m mod 3^(2^32 − j). Agrees with `py/zonemap.py`
after 2^20 rounds (n − 1 mod 2^64 and bit length). Trusted computation, not a Lean proof.

**Heuristic.** With `c` uniform and independent between rounds (it is, empirically, for each tail), the tail is a
recurrent Markov chain, and an excursion from the empty tail hits a halting tail with probability between about
10^-18 (the shortest path alone) and 10^-13 (no halting mass found with paths pruned below 10^-13). So the model
halts with probability 1, but only after some 10^13 to 10^18 rounds, when `n` has more than 10^12 digits. Like
Antihydra, the question is about the base-3 digits of an orbit of a 4/3-type map, and out of reach.

## Status

Open; reduced to the orbit of the round map. Lean, all by the kernel:

* `lean/Blank.lean` (generated): the halting configurations (`step_none_iff`); no halt in 10,000 steps by the
  kernel, in 10,000,000 by `native_decide`.
* `lean/Rules.lean` (generated by `py/rules.py` with `tools/py/bbtools/symtm.py`): `start`, `sweep0`, `sweep`, and
  the round ends `end_e1` ... `end_b3` for the tails empty (`e`), `011` (`a`), `010111` (`b`), for all `k`.
* `lean/Round.lean`: the sweeps by induction (`sweeps`, `to_end`); the round map `next` on the three tails and
  `round`; `blank_to_round`: blank tape reaches `R0 3 []` in 51 steps; `halting_round`: a round start with a deep
  tail halts.
* `lean/Zone.lean` (generic in the machine): the simulator around one long repeated block and its soundness for
  every number of copies (`arun_sound`, `arun_halt`).
* `lean/Reduction.lean`: the six shift rules, `roundMap`, `round_next`, `round_halt`, `orbit`, `halts_iff`,
  `halts_of_orbit`, `not_halts_of_orbit`; `first_rounds`: the map answers for the first 500 rounds of the orbit
  (kernel evaluation); `orbit_10`: after ten rounds, 579 ones and the empty tail.
* `lean/ReductionU.lean` (10 December 2026): the reduction with only a safety statement about the simulator assumed.
  `stuck` had three causes, handled separately: `n < 7` never happens after a round (the left zone never gets
  shorter, `leftLen_astep`, so a round leaves at least 8 ones, `roundMapF_ge`); running out of fuel is removed by
  making the fuel a parameter (`roundMapF f`, `orbitF f`) and quantifying it (a round that never ends is a run
  that never halts; `arun_complete`: if the machine finishes a round, some fuel finishes the simulation, by
  induction on the halting time); what is left is `ZoneSafe`: from `ini c T`, for every tail `T` and `c = 1, 2, 3`,
  `astep` never meets the block in a way no rule covers. `halts_iff_safe`: assuming `ZoneSafe`,
  `HaltsFromBlank ↔ ∃ f i, orbitF f i = .halt`. `roundMap_eq`: the old map is `roundMapF` with the old fuel.
  `ZoneSafe` holds for every tail by an exact pushdown reachability check with an 8-cell window (Python, thread
  "Package the exit-state pushdown tool"; now proved in Lean, next item), and by an independent
  event-level abstraction (an 8-cell window on the excursions into the right zone): the right zone reads
  `0111 0 ...` at the start of every cycle, the excursions after `A` crossings leave only in A or C reading 1,
  those after `D` crossings only in D or F reading 0.
* `lean/ZoneSafe.lean` (10 December 2026): **`zone_safe : ZoneSafe`**, so the reduction holds without
  hypotheses. `halts_iff_uncond : HaltsFromBlank ↔ ∃ f i, orbitF f i = .halt`.
  * The certificate is an invariant on simulator configurations, from the exact pushdown runs of
    `tools/py/pdsexit/zone.py` at K = 7.
  * Each configuration is cut to a key. The key holds the zone, the state and the block word. It also holds, for
    each zone's far side, a 7-cell window and the state of a far DFA for `((0|10|110)?(0110)*0101|101|01|1)?`.
  * The stack from the head to the block must be accepted by a 546-state automaton. Its labels carry the state of
    a stop DFA for `decode`'s head word followed by ones.
  * The certificate is generated into `lean/ZoneCert.lean` by `zonecert.py` (4,404 keys) and checked by
    `decide +kernel` in 18 chunks.
  * `lean/ZoneSafeCore.lean` and `lean/ZoneSafeStep.lean` are generic in the machine and the rules. `step_ok`
    proves that from the invariant, `astep` is never `stuck`, and the invariant is kept unless the stop predicate
    holds.
  * The machine's own lemmas: `stop_sound` (the stop predicate implies `decode`), and `inv_ini` (every `ini c T`
    is in the invariant, because its key depends only on `T.take 3`; `start_ok` checks the 45 cases).
  * Axioms: `propext`, `Classical.choice`, `Quot.sound`. The whole `lean/check.sh` takes about 1.5 minutes.
* `lean/OrbitFast.lean` (27 December 2026): **`k` rounds see only `n mod 3^k`** (`iterF_shift`): if they take `(n, T)` to
  `(n', T')`, they take `(n + 3^k h, T)` to `(n' + 4^k h, T')`. So `fast` makes `16 * 2^t` rounds by halving, with the
  tails in a table that is computed from the proved round map; `fast_sound`. `round_long`: the sweeps of a round take at
  least `5 floor((n-1)/3)^2` steps.
* `lean/OrbitLong.lean` (`lean/check_long.sh`, `native_decide`, 5 minutes): 2^28 rounds, **no halt in the first
  10^67,075,000 steps** (`orbit_long`). The tails of these rounds (49) are listed in `lean/OrbitTails.lean`.
* **No halt in the first 10^8180 steps by Lean's kernel alone (27 December 2026).** The kernel runs 32,768 rounds of the map from (11, empty tail), by halving (`fast`). About 20 seconds, 5 GB. (`long_run`, `lean/LongKernel.lean`)
* `lean/HaltDistance.lean` (`lean/check_distance.sh`, kernel, 3 minutes): **from the empty tail no length halts in the
  next 35 rounds** (`no_halt_35`, `orbit_safe_35`), and the lengths `93815654904456251 + 3^36 a` with empty tail all halt
  in the 36th (`halts_36`). So the round map alone does not exclude a halt. Table by `py/halt_distance.py`.

Computed: `py/zonemap.py` is the Lean round map in Python: `check 3000` compares it with a plain simulation of the
round (`py/roundmap.py`, two values of `t` per case) on 7,947 cases (tail, c), no mismatch, 4 halting cases, never
stuck; `orbit 2000000` (about 25 minutes). `py/roundmap.py check 22`: the plain round map against the machine for 22
rounds (1.4·10^8 steps); `graph 3000`: the tail graph and its halting tails. C (`tools/c/triage.c`): no halt in 10^9
steps.

## For later

* ~~Remove the hypothesis of `halts_iff`~~: done, `halts_iff_uncond` (`lean/ReductionU.lean`, `lean/ZoneSafe.lean`).
  A proof that every round *ends* for every tail is not needed for the reduction and is open: the excursions into
  the tail move right through runs of `0111` and, after a block `11`, through runs of `01`, several times over, and
  simple measures (tail length, the cells near the end of the tail) do not decrease; every tail of up to 16 cells
  ends. A search for DeepMind's kind of potential (k-gram weights with their far-end induction,
  `tools/weighted-ranking/`, 14 December) finds none for the stronger "every excursion right of a wall ends,
  for every tape": a cycle of local steps with zero total change blocks it, for k up to 5.
* Characterise the halting tails (all found so far contain `2, 1, 1, ..., 1, 2`) and compute the excursion
  halting probability exactly (the pruned DP in `py/roundmap.py`-style code is a start).

## Remainder classes (family survey)

- **Rounds between end events, by remainder class** (trusted). Sample the run whenever the head is in state A reading 0 with only 0s to its right. Read leftwards from the head, the tape is then `A U^m B`: one long periodic block between two short context words. For each class (A, U, B, m mod 3) the next sample is simulated for six values of m and extended as an affine map of m (with a cubic step count). Along the direct run from blank tape to 3·10^9 steps (31 events) the class map predicts the next event in all 20 rounds it applies to. This is an extrapolation checked by computation, not a proof. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD R A 0 check 3e9`
- **200 rounds of the class map without a halt** (heuristic). Iterated with exact integers from the event at step 70,452 of the run (A = `01001`, U = `0110`, m = 77, B = `0101`): 200 rounds without meeting a halting class; m then has 75 bits (about 10^46 steps of the machine). 9 distinct contexts occur, the longest of 13 cells. The iteration stops there, at a context too large for the six simulations (a second long block has formed); this is a limit of the tool, not an event of the machine. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD R A 0 orbit 200`

## Pages

- [`pages/holdouts/1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD/explainer.html`](../../pages/holdouts/1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD/explainer.html)
- [`pages/holdouts/1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD/proof-status.html`](../../pages/holdouts/1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD/lean/check.sh   # about 2 minutes
python3 holdouts/1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD/py/zonemap.py check 500
python3 holdouts/1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD/py/zonemap.py orbit 100000
python3 holdouts/1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD/py/roundmap.py check 22
```
