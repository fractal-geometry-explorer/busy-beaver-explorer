# 1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA

bbchallenge id 13743. Group G01. **A 3/2-Collatz map on a mixed with Euclid-like steps on a second number b**: the
machine halts exactly at b = 1 with a ≡ 0 (mod 4), which takes a near-coincidence of size about 1/a. **Lean's
kernel proves that the machine halts if and only if the orbit of the map from U(4, 3) reaches such an event**
(`halts_iff`), so whether it halts is now a question about the map alone. Sharper: **it halts exactly when the orbit
meets an event with a, b both even and b − a ∈ {4, −2}** (`halts_iff_coincidence`), and **no congruence modulo any
M ≤ 10,000 can rule that out** (`no_residue_proof`). The whole map below is proved in Lean (`nextAll`), though the
run from blank tape only ever meets its even-a half. The orbit is checked in Lean for 10⁵
passes (no halt in 10¹⁰⁰⁰⁰ steps). Open; probviously non-halting.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 0LC | 1RF |
| C | 1LE | 1RD |
| D | 0RC | 1RC |
| E | 0LA | 1LA |
| F | --- | 1RA |

## What it does

Sample the run when the head is in state A at the left end of the tape. From step 118 on, the tape is then

    U(a, b)  =  A> 011011 1^a 0 1^b        or        V(a, b)  =  A> 1110 1^a 0 1^b

or the configuration 3 steps after a V-event, which is skipped. Write s for the letter of the start and o for the
other one. The next U/V-event is:

| case | from U | from V |
|---|---|---|
| a ≡ 0 (4), b odd ≥ 7 | s((3a+16)/2, b−5) | s((3a+20)/2, b−5) |
| a ≡ 0 (4), b = 1 | **HALT** | **HALT** |
| a ≡ 0 (4), b = 3 | V(4, (3a+16)/2) | V(2, (3a+22)/2) |
| a ≡ 0 (4), b = 5 | V(4, (3a+14)/2) | U(4, (3a+18)/2) |
| a ≡ 2 (4), b odd | o((3a+10)/2, b) | o((3a+10)/2, b) |
| a ≡ 1 (4), b odd | o((3a−3)/2, b+8) | o((3a−7)/2, b+8) |
| a ≡ 3 (4), b odd | s((3a+3)/2, b+3) | s((3a+3)/2, b+3) |
| a, b even, b ≥ a+4 | s(3a+6, b−a−3) | s(3a+8, b−a−3) |
| a, b even, b ≤ a−2 | o(3b+4, a−b−1) | o(3b+4, a−b−1) |
| a, b even, b = a | V(4, 3a+6) | V(2, 3a+9) |
| a, b even, b = a+2 | V(2, 3a+11) | V(4, 3a+10) |
| a odd, b even, b ≥ a−7 | s(3a−5, b−a+8) | s(3a−5, b−a+8) |
| a odd, b even, b ≤ a−13 | o(3b+26, a−b−12) | o(3b+24, a−b−12) |
| a odd, b = 0 | o(6, a−3) | o(6, a−3) |
| a odd, b = a−11 | V(4, 3a−5) | V(2, 3a−4) |
| a odd, b = a−9 | V(2, 3a) | V(4, 3a−3) |

These rules hold for a ≥ 15. For odd a < 15 they need b ≥ 30, and then the a ≡ 1 cases change (a = 1, and
s((3a−7)/2, b+7) for 5 ≤ a ≤ 13; see `step` in `py/emap.py`). When both a < 15 is odd and b < 30, the next event is
found by direct simulation.

So when b is odd, a is multiplied by 3/2 and b moves by −5, 0, +8 or +3. When both are even, the smaller number is
subtracted from the larger and a is tripled, and the two swap when b was the smaller. It is a Collatz step mixed with
a step of Euclid's algorithm.

From blank tape: U(4, 3) at step 118, V(4, 14), V(20, 7), V(40, 2), U(10, 37), …, U(100, 7), U(158, 2),
V(10, 155), …, U(74180, 24362) at step 8,744,109,161.

**Halting condition.** The machine halts exactly at U(a, 1) or V(a, 1) with a ≡ 0 (mod 4); the head then reads a 0
in state F. The −5 rule makes b even, so b = 1 can only come out of a subtraction leaving exactly 1, which needs
b ∈ {a−2, a+4, a−7, a−13} (or b = 1 already, carried by an a ≡ 2 step). Along the run a is always even, which leaves
b = a − 2 and b = a + 4, and every event with b = 1 halts: with a ≡ 2 (mod 4) the map keeps b = 1 and sends a + 10
to 3(a + 10)/2, which loses a factor 2 each pass until a ≡ 0 (mod 4). Lean proves both facts (below).

**Heuristic.** A halt therefore needs a coincidence of size about 1/a. Iterating the map from 20,000 random starts
at each scale S (a ∈ [S, 2S), b ∈ [0, 2S)) gives halting frequencies 2.0·10⁻², 2.5·10⁻³ and 2.1·10⁻⁴ for
S = 10², 10³ and 10⁴: about 2/S. Along the run a grows exponentially (about 0.1 decimal digits per pass), so the
total chance is dominated by its first terms. It is about 3·10⁻⁵ from the last simulated event and about 10⁻⁹⁶⁶⁰⁰
after the 10⁶ passes iterated. Probviously non-halting.

## What is proved

| level | result | where |
|---|---|---|
| kernel | the halting configurations; no halt in 10⁴ steps | `lean/Blank.lean` (generated) |
| native | no halt in 10⁷ steps | `lean/Blank.lean` |
| kernel | **the map for every even a**: from `Ev F a b` (a even) the machine reaches the event `next F a b` gives, in exactly the steps it gives (`next_sound`); `next` is defined at every event with a even, a ≥ 2, b ≥ 1 except the halting events a ≡ 0 (4), b = 1 (`next_isSome`); every pass takes at least one step (`next_pos`). Axioms propext, Quot.sound | `lean/Map.lean`, `lean/Cases.lean` |
| kernel | **the odd-a rows**: `nextOdd F a b` (every odd a ≥ 15, any b; every odd a < 15 with b ≥ 30) is sound (`nextOdd_sound`) and defined there (`nextOdd_isSome`). 48 case theorems. Axioms propext, Quot.sound | `lean/MapOdd.lean`, `lean/OddCases.lean` |
| kernel | **the corner** odd a < 15, b < 30: all 420 events reach a next event (none halts), a table run on the list simulator (`nextCorner_sound`, `nextCorner_isSome`) | `lean/Corner.lean` |
| kernel | **the whole table**: `nextAll` (even part, odd rows, corner) is sound (`nextAll_sound`) and defined at every event with a odd, and with a even, a ≥ 2, b ≥ 1 except the halting events (`nextAll_isSome`) | `lean/MapAll.lean` |
| kernel | blank tape reaches U(4, 3) in 118 steps (`init_U`); **if the orbit of `next` from U(4, 3) never gets stuck, the machine never halts** (`not_halts_of_orbit`); the first 3,000 passes are not stuck: no halt in the first 10⁵⁰⁰ steps (`orbit_3k`, `no_halt_3k`); pass 34 is U(35354, 10986) at step 1,916,511,832, as direct simulation finds (`orbit_34`) | `lean/Orbit.lean` |
| kernel | **the halting events halt**: from U(a, 1) or V(a, 1) with a ≡ 0 (mod 4), a ≥ 4, the machine reaches `1^n F> 0` (n = 3a/2 + 8 for U, 3a/2 + 9 for V) and stops (`halt_event`) | `lean/HaltIff.lean`, `lean/HaltCases.lean` |
| kernel | **halts iff**: the machine halts from blank tape exactly when, for some k, the k-th event of the orbit of `next` from U(4, 3) has a ≡ 0 (mod 4) and b = 1 (`halts_iff`); equivalently, when the orbit is undefined at some k (`halts_iff_stuck`). Along the orbit a stays even, a ≥ 2 and b ≥ 1 (`orbit_inv`), so `next_isSome` leaves only the halting events as places to get stuck. Axioms propext, Classical.choice, Quot.sound | `lean/HaltIff.lean` |
| kernel | **halts iff b = 1**: the machine halts exactly when the orbit reaches any event with b = 1 (`halts_iff_b1`; `next_b1` is the a ≡ 2 (mod 4) step). **Halts iff a Euclid coincidence**: exactly when the orbit meets an event with a, b even and b = a + 4 or b = a − 2 (`halts_iff_coincidence`): a pass ends at b = 1 only from b = 1 or from such an event (`next_to_b1`), and such an event always goes to b = 1 (`next_of_coincidence`). Axioms propext, Classical.choice, Quot.sound | `lean/Coincidence.lean` |
| native | **no congruence proof**: for 1 ≤ M ≤ 10,000, every property of (letter, a mod M, b mod M) that holds along the orbit also holds at a valid coincidence event (`no_residue_proof`); the orbit's first 10⁵ passes meet b − a ≡ 4 or −2 (mod M) for each such M (`sweep_100k`; the last is M = 9,837 at pass 95,434) | `lean/Coincidence.lean` |
| native | the first 10⁵ passes are not stuck: no halt in the first 10¹⁰⁰⁰⁰ steps (`orbit_100k`, `no_halt_100k`) | `lean/Orbit.lean` |
| native | **no halt in the first 10^50,000,000 steps**: many passes at once from the last and the leading digits (97 minutes) | `no_halt_far`, `lean/FarRun.lean` |
| kernel | **no halt in 10^25384 steps** by the kernel alone: 131,072 events of the map from U(4, 3) (`kn` is `next` without the step counts) (about 1.5 minutes) | `long_run`, `lean/LongKernel.lean` |
| trusted | the whole map, odd a included (now also proved, above): all 7,980 covered starts with a < 60, b < 70 and 300 random starts with 15 ≤ a < 2000 agree with direct simulation, as do 84 starts with odd a < 15 and 30 ≤ b < 3000; the halting events do halt (same grid) | `py/emap.py grid 60 70`, `py/emap.py random 300 1` |
| trusted | the 38 U/V-events of the blank run up to 8.7·10⁹ steps follow the map | `py/emap.py blank 1.2e10` |
| trusted | 10⁶ passes from U(4, 3) without a halt (both numbers then have about 96,600 digits) | `py/emap.py far 1000000` |
| trusted | at the even/even events of 10⁵ passes, b − a hits 4 and −2 mod 2^j·3^i as often as a uniform even number (M = 8 … 5,832); b > a at a third of them, so b − a has no lower bound; record lows of \|b − a\|/a fall like 1/passes (10^−3.9 by pass 98,298). The only rigid residue: a ≡ 2 (mod 3) at U-events, a ≡ 1 at V-events. Up to M = 30,000 the coincidence residues are met within 3·10⁵ passes except M = 24,463 | `py/residues.py equi 100000`, `near 100000`, `hits 300000 30000` |
| heuristic | P(halt) ≈ 2/a; about 10⁻⁹⁶⁶⁰⁰ after the iterated passes | above |

The map sends even a to even a (every rule's new a is even when a is), so the odd-a rules of the table are never
used from blank tape. They are proved anyway (`lean/MapOdd.lean`, `lean/Corner.lean`), so the whole table is in
Lean (`nextAll`, `lean/MapAll.lean`).

### How the map is proved

`py/gen_map.py` writes `lean/Cases.lean`: 32 case theorems, 16 for U and 16 for V. They are a ≡ 2 (4) with b odd;
a ≡ 0 (4) with b odd ≥ 7, b = 3 and b = 5; and a, b even with b ≥ a+4, b ≤ a−2, b = a and b = a+2. Each family has
a generic part (e.g. U(4x+8, 2y+7)) and the few small values of a (or b) below it. A case is a chain: the a block
regrouped into the repeats a loop needs, a segment proved by the symbolic simulator, one loop and the rest of the
way. The loops are `la`, `lb` (a round of the b-odd phase, for a ≡ 2 and a ≡ 0 mod 4: `L (111111)^i 111111 0 C> 111
(1111)^(x+1) 11 0 (11)^y 1` and the like) and `e1`, `e2` (a round of the Euclid phase, a block or b block the
shorter: `L (111111)^i 111111 0 C> (11)^(x+1) 1 0 (11)^(x+y) 11`). Each is proved for one round and iterated by
induction. The loop instance is found by unifying the loop template with the configurations of a symbolic run.
When the run needs `(w)^n w = w (w)^n` to go on, the tape is re-bracketed automatically. The expected next event
comes from `py/emap.py`, fitted linearly at sample points, and Lean checks it. `py/gen_mapdef.py` writes
`lean/Map.lean`: `next` tries the cases in order, recovering x, y from a, b by division, and `next_sound`,
`next_isSome` and `next_pos` follow branch by branch. The chaining framework is
`../1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD/py/chain.py` (with `symtm2.py` there); `lean/Chain.lean` is a copy of
that folder's.

### How the converse is proved

`py/gen_halt.py` writes `lean/HaltCases.lean` the same way: U/V(4x+8, 1) run through the `lb` loop of `Cases.lean`
to `1^(6x+20) F> 0` (U) or `1^(6x+21) F> 0` (V), and a = 4 is one concrete run. `lean/HaltIff.lean` (by hand) proves
the orbit invariant branch by branch on `next` (a lemma that splits one `if` of the chain at a time) and joins
`halt_event` with `not_halts_of_orbit`.

### How the coincidence form is proved

`lean/Coincidence.lean` (by hand). `next_to_b1`, `next_of_coincidence` and `next_b1` split `next` one `if` at a time,
as `orbit_inv` does, but forget the negated conditions of the branches not taken (`ite_cases'`), which keeps `omega`
fast. `halts_of_b1` writes a + 10 = 2^j·m with m odd and inducts on j. `sweep` walks the orbit once and drops from a
list of moduli every M at which an event has the residues of a coincidence; `sweep_spec` turns its result into an
orbit event, and `no_residue_proof` builds the coincidence event (a, a + 4) or (b + 2, b) with the same residues.

### How the odd rows are proved

`py/gen_odd.py` writes `lean/OddCases.lean`. With a odd, after the first sweep the cells left of the head are a
plain run of 1s from blank tape, so the loops are `0^inf 1^r (111111)^i A> 0 ...` with r < 6: `ob0`, `ob2` (b odd,
the a block loses four 1s a round) and `oe1`, `oe2` (both blocks even, each loses two). The families are a ≡ 1 and
a ≡ 3 (mod 4) with b odd, and b ≥ a−7, b ≤ a−13, b = 0, b = a−11, b = a−9 with b even (all for a ≥ 15), and for each
odd a < 15 the two families b = 2y+30, 2y+31. `py/gen_odddef.py` writes `lean/MapOdd.lean` from `oddcases.json`.

One fix was needed: the symbolic prover chains its segments with `steps_seq`, so each meeting point is a
definitional equality, and with repeats like `rep (x + 5) [1,1,1,1,1,1]` on the tape and the two sides written
differently (`app [] (rep 1 w X)` against `rep 1 w X`) Lean's defeq check takes minutes (the kernel timed out).
`gen_odd.py` bridges every meeting point instead with an equation that `simp only [app_nil, app_cons, rep_succ,
rep_zero]` proves, rewriting both sides to the same normal form; the file then checks in 25 s.

`py/gen_corner.py` writes `lean/Corner.lean`: the 420 corner events with their next events and step counts, found
by direct simulation (and checked against `emap.direct`), run in chunks of 30 by the kernel.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA/lean/check.sh   # about 3 min
holdouts/1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA/lean/check_far.sh   # 10^50,000,000 steps, compiled code, 97 minutes
cd holdouts/1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA/py
python3 gen_map.py && python3 gen_mapdef.py   # regenerate lean/Cases.lean, cases.json, Map.lean (a few min)
python3 gen_halt.py                           # regenerate lean/HaltCases.lean (a few s)
python3 gen_odd.py && python3 gen_odddef.py   # regenerate lean/OddCases.lean, oddcases.json, MapOdd.lean (4 min)
python3 gen_corner.py                         # regenerate lean/Corner.lean (a few s)
python3 emap.py grid 60 70        # the map against direct simulation (1.5 min)
python3 emap.py random 300 1      # random large starts (2 min)
python3 emap.py blank 1.2e10      # the blank run's events against the map (2.5 min)
python3 emap.py far 1000000       # 10^6 passes (4 min)
python3 emap.py mc 1000 20000     # halting frequency from random starts of size 1000
python3 rare_count.py bound       # events that meet a special pair against the proved bound; also: sum, sizes (a few s each)
python3 residues.py hits 100000 10000   # the moduli of no_residue_proof (12 s)
python3 residues.py equi 100000         # b − a mod 2^j 3^i against uniform
python3 residues.py near 100000         # record lows of |b − a|/a, sign of b − a
```

`py/emap.py` uses `../1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/py/g01tools.py` and its C simulator `c/from.c`.

## No halt in 10^50,000,000 steps, in Lean (27 December 2026)

A pass reads a modulo 4 and b modulo 2, and when both are even it compares a and b. So the last digits of the two numbers decide the remainders of the next passes, the leading
digits decide their comparisons, and the digits between do not matter for a long while. These passes together are one affine map with a power of 2 as denominator.

- `tools/lean/TM/EndsWalk.lean` finds it by halving both ends: half of the last and half of the leading digits give the first passes, these are applied to all digits, and what is then certain gives
  the rest. The error of the leading digits is carried along and checked at every comparison (`jump_sound`, `run_sound`, kernel, for any map of this kind).
- `lean/Far.lean`: the map as such a walk (`rule`, by `next_sound` for large numbers). Where a and b are within 7 of each other the walk does not decide; there one pass of `next` is made on the exact numbers.
- `lean/FarRun.lean` (`native_decide`, compiled code, 97 minutes, `lean/check_far.sh`): the orbit from U(4, 3) until both numbers have 25 million decimal digits; the next pass alone takes more than 10^50,000,000
  steps, which `next` counts exactly. **No halt in the first 10^50,000,000 steps.** Before: 10^25,384 in Lean and 10^253,351 by a program.

## How few pairs halt (27 December 2026)

**Lean (`count`, `rare`, `lean/Rare.lean`, kernel).** Call a + b the size of an event. A halt can only come after one of seven
kinds of special pairs: b = 1, 3, 5 with a ≡ 0 (mod 4), or b = a − 2, a, a + 2, a + 4 with both even. For either letter and for every N and k: of all
events with a even and sizes in [N, N + 2^k), at least 2^k·(N − 2)/2 of them (`pairs`), **at most 25·2^k meet a special pair within k passes**, a
share of at most 50/(N − 2). All the others make at least k machine steps without a halt (`runs`). For any block of M sizes the bound is
15M + 10·2^k (`count`).

**Why.**

* Fix a sequence of moves and one kind of special pair. The starts that make these moves and end there lie on one line, multiples of one
  step (P, R) apart (`Ln`). For b = 1, 3, 5 the step is (4, 0), for the other four kinds (2, 2). One more move in front makes
  (P, R) into (2P, 3R) for the two moves with b odd, and into (P, P + 3R) or (P + 3R, P) for the two subtractions. The parity
  of b says which moves can stand in front.
* The points of such a line have sizes that are multiples of P + R apart, so each sequence of moves takes at most one start out of P + R sizes in
  a row (`step_count`).
* The sum of 1/(P + R) over all sequences of moves, of any length, and all seven kinds is finite and at most 15 (`pe_step`, `po_step`,
  with potentials made of 1/(P + R), 1/(P + 2R) and 1/(P + 3R)).

**Counts.** For the halting kinds the same sum predicts about 2.2 halting events of each size (0.5 with b = 1 at the start, and
0.87 for each of b = a + 4 and b = a − 2; `py/rare_count.py sum`, extrapolated). Following every start until it is 2^30 times larger gives
(`py/rare_count.py sizes`)

| sizes a + b | halting per size, from U | from V | meeting any special pair, from U | from V |
|---|---|---|---|---|
| 100 to 199 | 2.06 | 2.03 | 7.95 | 7.73 |
| 400 to 499 | 2.12 | 2.29 | 8.41 | 8.68 |
| 1600 to 1659 | 2.18 | 2.22 | 8.05 | 8.20 |
| 6400 to 6419 | 1.70 | 1.85 | 7.25 | 7.60 |

So about two events of every size halt, out of about N/2, no matter how large the size is. This is the reason for the measured 2/S law
above, which was only an observation before. After the 10⁶ passes iterated, a and b have about 96,600 digits. Among events of that size at
most one in 10^96,500 halts within the next 320,000 passes. This counts events. It does not say anything about the one event of the
real run, so the machine stays open.

## Further work

- Halting is now exactly the arithmetic statement that the orbit of `next` from U(4, 3) meets b − a ∈ {4, −2} with
  both even (`halts_iff_coincidence`). Residue invariants are ruled out for every modulus up to 10,000
  (`no_residue_proof`), and b − a changes sign, so it has no lower bound. Nothing short of a Collatz-type argument
  is in sight.

## Pages

- [`pages/holdouts/1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA/explainer.html`](../../pages/holdouts/1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA/explainer.html)
- [`pages/holdouts/1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA/proof-status.html`](../../pages/holdouts/1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA/proof-status.html)
