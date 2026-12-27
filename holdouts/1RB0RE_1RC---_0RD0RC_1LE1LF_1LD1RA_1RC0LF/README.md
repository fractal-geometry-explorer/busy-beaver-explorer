# 1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it halts**, by a trusted computation, not a kernel proof. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 92948. A Collatz-like map that multiplies by powers of 3/2: phase starts [1] (10)^x 1110 go to x' ≈ (3/2)^k·x, with k set by the low binary digits of x; the orbit from blank tape stays in the decoded cases for 63 phases, up to x ≈ 2.2·10^15.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RE |
| B | 1RC | --- |
| C | 0RD | 0RC |
| D | 1LE | 1LF |
| E | 1LD | 1RA |
| F | 1RC | 0LF |

## What it does

Phase start `P(pre, x)`: the tape `[1] (10)^x 1 1 1 0` with D at the right end (blank to the right); `pre` = 1 when the
leading 1 is there. The run from blank tape is at P(1, 3) after 34 steps, P(0, 9) after 139, P(1, 18) after 520.

**Rounds** (proved, `lean/Rules.lean`): `(10)^(x+2) 1110 (00)^g 00 D>` → `(10)^x 1110 (00)^(g+3) 00 D>` in 4g + 26
steps (and `first_round` from no gap): two `10`s leave the stack, six 0s join the gap. At the end the gap becomes the
new stack.

**Phase map** (checked by simulation for all 225 decoded cases with x ≤ 120, `py/phasemap.py`):

| from | to |
|---|---|
| P(0, x) | P(x mod 2, 3⌊x/2⌋ + 6) |
| P(1, 2i+1) | P(0, 3i + 6) |
| P(1, 4i+2) | P(1, 9i + 15) |
| P(1, 8i) | P(1, 27i + 18) |
| P(1, 8i+4) | splits further: 32i+20 → P(0, 243i+202), 32i+28 → P(0, 243i+264) (i ≤ 3); 4 → P(0, 193), 12 → P(1, 3771), 36 → P(1, 492); 44, 68 > 10^8 steps |

Slopes 3/2, 9/4, 27/8, ..., 243/32. The blank orbit: P(1,3), P(0,9), P(1,18), P(1,51), P(0,81), P(1,126), P(1,294),
P(1,672), P(1,2286), P(1,5154), P(1,11607), P(0,17415), P(1,26127), P(0,39195), ... (agrees with the run to
1.8·10^9 steps), 63 phases in the decoded cases, to P(1, 2162240868156300) ≡ 4 (mod 8).

## Halting

Only B1 halts; B is entered only from A0, A only from E1: halts iff `E> 1 0 1`. Not seen in any run. CTL K = 3..6:
halts remain; n-gram CPS 3..7 fails.

## Notes for later

- Prove the phase ends (the gap is turned into a stack one `10` at a time; needs an induction with the intermediate
  shape) and the P(1, ·) levels; find the general rule for P(1, 2^k·odd).

## Remainder classes (family survey)

- **Rounds between end events, by remainder class** (trusted). Sample the run whenever the head is in state A reading 0 with only 0s to its right. Read leftwards from the head, the tape is then `A U^m B`: one long periodic block between two short context words. For each class (A, U, B, m mod 2) the next sample is simulated for six values of m and extended as an affine map of m (with a cubic step count). Along the direct run from blank tape to 3·10^9 steps (21 events) the class map predicts the next event in all 15 rounds it applies to. This is an extrapolation checked by computation, not a proof. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF R A 0 check 3e9`
- **324,068 rounds of the class map without a halt** (heuristic). Iterated with exact integers from the event at step 8,412 of the run (A = `(empty)`, U = `01`, m = 82, B = `(empty)`): 324,068 rounds without meeting a halting class; m then has 189,575 bits (about 10^114,135 steps of the machine). 30 distinct contexts occur, the longest of 8 cells. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF R A 0 orbit 324068`
- **Some remainder classes halt** (heuristic). Breadth first from the starting context, with every remainder at every context (whether or not the numbers can really produce that sequence of remainders, and only for m large compared with the contexts): 5,000 contexts expanded, 5,016 found, to depth 922. **79 classes halt.** The nearest one is reached by the remainders 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1^3 0 1^3 0 1^3 (42 rounds, moduli as above), ending at B = `1^4`. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF R A 0 bfs 5000`

## Pages

- [`pages/holdouts/1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF/explainer.html`](../../pages/holdouts/1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF/explainer.html)
- [`pages/holdouts/1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF/proof-status.html`](../../pages/holdouts/1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF/lean/check.sh
```

## Vampire family

This machine is one of seven holdouts that are one core table with F0 varied
([`bb6-vampire-family/README.md`](../../bb6-vampire-family/README.md)): renamed, it is the core with F0 = 1RB
started in state E. **Proved in Lean** ([`bb6-vampire-family/lean/Machines/H92948.lean`](../../bb6-vampire-family/lean/Machines/H92948.lean)):
the machine halts from blank tape iff the explicit map `VRB.oiter` on (context, n) reaches a halting table entry
(`halts_of_check`, `not_halts_of_forall`); the first 2^18 passes of that map do not halt (`native_decide`), so the
machine runs more than 10^45000 steps. Thomas Reus's
[vampire-family repository](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---)
reports a halt of its orbit O2 near 10^12 passes, found by computation; that is not reproduced or proved here.

**Same orbit as a machine that halts (December 2026).** `bb6-vampire-family/lean/Orbits.lean` proves (kernel only)
that the E-event maps of the three core variants agree after a shift of n, so this machine's orbit is the orbit of
`1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---` (and of the third O2 machine), pass for pass: same contexts, same halting
entries (`O2.check_XY`, `O2.check_XZ`, `O2.halts_iff`). That orbit was run exactly to the halting rule `1111011` at
pass 731,899,010,930, every context in the table. So this machine **halts by computation** at its pass 731,899,010,930; a
Lean proof needs one run of the 2-adic checker (`H*.halts_of_seg` or `O2.halts_of_check_Z`).

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD`](../1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD/README.md): rename A→F, B→A, C→B, D→C, E→D, F→E; it is this table started in state B

<!-- end of related machines -->
