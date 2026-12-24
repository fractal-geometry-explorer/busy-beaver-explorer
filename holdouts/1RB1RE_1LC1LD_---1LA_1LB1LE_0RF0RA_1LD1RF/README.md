# 1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it halts**, by a trusted computation, not a kernel proof. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 116538. **It halts**, by an outside certified computation (29 November 2026, see "Status"). The run
reduces (proved in Lean) to a Hydra-like iteration `X -> floor(3X/2) + 5` whose epochs end by c mod 4; epoch 4's end
decides on a parity of a number with about 10^13 digits, and that parity was computed: odd, so a halt.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RE |
| B | 1LC | 1LD |
| C | --- | 1LA |
| D | 1LB | 1LE |
| E | 0RF | 0RA |
| F | 1LD | 1RF |

## What it does

Stop the machine whenever the head, in state F, stands just right of everything written. From step 139 on the tape
is then always

    P c u x  =  0^inf 1^c (01)^u 0 0 (10)^x F> 0^inf          (u = 2 or 3)

- **Bounce** (`bounce`, `bounce_iter`): `L (01)^(x+2) 0 0 (10)^(y+1) F>` becomes `L (01)^x 0 0 (10)^(y+4) F>` in
  4y+18 steps: each trip of the head moves two `01` pairs from the middle into three `10` pairs on the right.
- **Phase** (`phase`): when the middle is used up the head bites 4 ones off the left run (`glue2`, `glue3`) and
  rebuilds the middle. With `X = x + u + 4`:

      P (c+4) u x  ->  P c (2 + X mod 2) (3 floor(X/2) - 1)

  so in terms of X it is the Hydra-like map `X -> floor(3X/2) + 5`.
- **Epoch**: starts at `P c 3 5`, makes `floor(c/4)` phases, then `r = c mod 4` and u decide (`end*`, x >= 16):

  | r | u = 2 | u = 3 |
  |---|---|---|
  | 0 | halt | `P (2x+5) 3 5` |
  | 1 | `P (2x+5) 3 5` | halt |
  | 2 | halt | halt |
  | 3 | `P (2x+8) 3 5` | `P (2x+10) 3 5` |

From blank tape (`py/epochs.py`):

    epoch 0   P 3 3 5                 step 139       0 phases, r = 3
    epoch 1   P 20 3 5                step 364       5 phases, r = 0, u = 3
    epoch 2   P 297 3 5                              74 phases, r = 1, u = 2
    epoch 3   P 459271258863231 3 5   ~10^28 steps   114,817,814,715,807 phases, r = 3: a new epoch for sure
    epoch 4   P c4 3 5                c4 = 2x+4+2u has about 2*10^13 digits, c4 mod 4 = 2(x+u) mod 4

## The recursion in rule form

As the bbchallenge wiki writes Antihydra's: exact tapes, then rules with exact step counts. One family (the P of
`lean/Phase.lean`), u = 2 or 3; X = x + u + 4, h = floor(X/2):

    P(c, u, x) := 0^∞ 1^c (01)^u 0 0 (10)^x F> 0^∞

    0^∞ A> 0^∞     --139-->                         P(3, 3, 5)
    P(c+4, u, x)   --12x + 8u + 6h² + 4h + 50-->    P(c, 2 + X mod 2, 3h − 1)    x ≥ 1   (phase)
    P(0, 3, x)     --8x + 131-->                    P(2x + 5, 3, 5)             (same tape as P(1, 2, x))
    P(3, 2, x)     --12x + 157-->                   P(2x + 8, 3, 5)
    P(3, 3, x)     --12x + 165-->                   P(2x + 10, 3, 5)
    P(0, 2, x)     --6x + 24-->                     HALT                        (C reads 0)
    P(1, 3, x)     --10x + 56-->                    HALT                        (through P(0, 2, x + 3))
    P(2, 2, x)     --10x + 52-->                    HALT
    P(2, 3, x)     --10x + 58-->                    HALT

Each target is the first P tape reached, except that P(1, 3, x) is the same tape as P(0, 4, x), the middle of a phase
from P(4, u, x), and is not counted as a visit (one more bounce, 4x + 14 steps, leads to P(0, 2, x + 3)). The rules
are `phase`, `end_some`, `end_none` (x ≥ 16) and `P_first` of `lean/Phase.lean`, with `halts_iff`. Step counts in
Lean: the start (`P_start`), `P_first`, the end rows (`P_end03`, `P_end32`, `P_end33`; `end02`, `end13`, `end22`,
`end23` of `lean/Rules.lean` count up to C on a 0, the table adds the halting step). The phase is built from counted
moves (`glue2`, `glue3`, `bounce'`) but `bounce_iter` does not keep the count: its total is checked against direct
simulation (`py/steps.py`: 2,560 tapes including 320 halting ones, the end rows also for x < 16, and every P tape of
the first 10^8 steps of the run), not stated in Lean. The bbchallenge wiki page uses other coordinates; its epoch
starts B(m) are P(m − 4, 3, 5). Example: P(6, 2, 16) -> P(2, 2, 32) -> halt takes 1,028 + 372 = 1,400 steps.

## Status

**Halts: decided by an outside certified computation, accepted here on 30 November 2026.** The part that is not a
formal proof is the computation of one bit, which rests on a probabilistic certificate.

- `lean/HydraPoint.lean`, `hydra_point_halts` (kernel, standard axioms only): if `H^m(10)` is odd, with
  `H(n) = floor(3n/2)` and `m = 114,817,814,715,809`, the machine halts from blank tape. Along the phases
  `S = x + u + 14` follows `H` exactly (`S_ph`); epoch 3 makes `459271258863231 / 4 = 114,817,814,715,807` phases from
  `(u, x) = (3, 5)`, where `S = 22 = H(H(10))`; odd `S` at its end means `c4 mod 4 = 2`, and `r = 2` always halts.
- Outside: [Yeyito777/bbchallenge-discoveries, `bb6-hydra-point`](https://github.com/Yeyito777/bbchallenge-discoveries/tree/main/bb6-hydra-point)
  (Yeyito, 29 November 2026, commit `bc68650`; the work was done by AI agents and has not yet been reviewed by a
  person) computed `H^m(10) mod 2^64 = 0x09fe79b53711fae7`, **odd**, in 94 hours on one 192-core, 1.5 TB AWS machine.
  Method: the halving identity `H^k(2^k q + r) = 3^k q + H^k(r)` as a divide-and-conquer recursion with FFT products,
  carrying only low bits (`H^k(x) mod 2^w` depends only on `x mod 2^(k+w)`); a separate 266-line checker recomputed
  every 4,096-step leaf and checked each of 16 segment identities `2^N X + sum e_i 2^i 3^(N-1-i) = 3^N x0` modulo four
  random 61-bit primes (false accept below 2.7e-17). Their Rocq theorems `hydra_point_halts` (the bit decides halting,
  from the raw table) and `hydra_point_from_run` (the checked identities give the bit) are closed.
- Checked here on 30 November 2026: their Rocq files compile with Coq 8.20.1 in 32 s, `Print Assumptions` closed for
  all four theorems, on busycoq files byte-identical to busycoq's BB6 branch; `python3 -I run/check_run.py` prints
  `ALL CHECKS PASSED`; our own Lean model gives the same implication (above) and the same m. Their coordinates:
  `B(c) = A(c, 10)` with `A(a, n) = 0^inf 1^a (01)^(n-9) 0 A> 0^inf`, so their `B(459271258863235)` is our
  `P 459271258863231 3 5` (the wiki's `B(m)` is `P(m - 4, 3, 5)`).
- Not checked here: the computation itself (not repeated), and the 15 recorded 64-bit high limbs, which the
  certificate does not cover (their PROOF.md section 5). A second independent run would cost about 4 days and $300.
- Feasibility of an independent check (14 December 2026, [`INDEPENDENT_CHECK.md`](INDEPENDENT_CHECK.md)): no shortcut is
  known, and it needs a second full run, which project machines cannot do (about 5 TB of live numbers). An independent
  70-line implementation (`c/hydra_indep.c`) agrees with Yeyito's rebuilt engine up to 2^32 + 33 steps. The published
  release lets outsiders re-check only 1 of the 16 certificate segments and none of the 15 high limbs, and one wrong
  low bit in a high limb flips the answer.
- The halt comes at the end of epoch 4, after a number of steps whose digit count has about 2*10^13 digits.

Before the outside result (8 November 2026):

Proved in Lean (`lean/Phase.lean` on top of the generated `lean/Rules.lean`, all for all parameters, kernel-checked):

- `phase`, `phases`: the phase rule, k phases.
- `end_some`, `end_none`: the epoch-end table above.
- `halts_iff : HaltsFromBlank ↔ ∃ k, epochs k = none`, where `epochs 0 = some 3`,
  `epochs (k+1) = (epochs k).bind ends` and `ends c` runs `c/4` phases from `(u, x) = (3, 5)` then the table.
- `epochs_first`: `epochs 1 = some 20`, `epochs 2 = some 297`, `epochs 3 = some 459271258863231`
  (`decide +kernel`); `epochs_4`: epoch 3 ends in a new epoch (459271258863231 mod 4 = 3). So no halt before the
  end of epoch 4.

Evidence: `py/epochs.py check 400` compares the model with an exact accelerated simulator (`py/fastsim.py`) on the
first 400 P configurations (into epoch 3, about 10^114 steps): no mismatch. `py/epochs.py ends` runs all eight
epoch-end cases at x = 1000..1002. The C simulator finds no halt in 10^9 steps.

Heuristic: the end of epoch 4 is a halt if x+u is odd at the end of epoch 3 (r = 2), or if it is even and epoch 4's
last u is 2. With fair-coin parities: halt there with probability 3/4, eventually with probability 1 (r = 3 is
always followed by r = 0 or 2, r = 2 always halts). The halting step count would have about 10^(2*10^13) digits.

What is open: the parity of x+u after 1.15*10^14 phases of `X -> floor(3X/2)+5` from X = 12. Computing it needs the
low `N - n` bits of the n-th iterate, numbers of up to about 4*10^13 bits, about 10^27 bit operations; no shortcut
is known (as for Hydra/Antihydra).

### Next steps

- A smarter way to get the parity of x+u at the end of epoch 3 (2-adic structure of `floor(3X/2)+5`)? Nothing
  short of the full iteration is known for maps of this kind.

## Pages

- [`pages/holdouts/1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF/explainer.html`](../../pages/holdouts/1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF/explainer.html)
- [`pages/holdouts/1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF/proof-status.html`](../../pages/holdouts/1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF/lean/check.sh
python3 holdouts/1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF/py/epochs.py            # the epochs
python3 holdouts/1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF/py/epochs.py check 400  # model vs simulator
python3 holdouts/1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF/py/epochs.py ends       # the eight end cases
python3 holdouts/1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF/py/steps.py            # the rule table and its step counts against direct simulation
python3 holdouts/1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF/py/rules.py > holdouts/1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF/lean/Rules.lean
```
