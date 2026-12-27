# 1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---

bbchallenge id 145615. A Collatz-like map on the number of 1s: S(3j) → S(10j+12), S(3j+1) → S(10j+14), S(3j+2) → S(10j−2) plus a remnant `0 (10)^6 1111`; with the remnants, the map is proved in Lean through 61,963 phases from blank tape (a halt would come after more than 2^6953 steps, kernel), then meets the nested-remnant case, which is the carry of the stack map phi of its same-table relative: the machine halts only if the orbit of phi reaches a small uncovered stack (kernel), and a halt takes more than 2^1221241 steps (compiled evaluation).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RE |
| B | 1LC | 0RA |
| C | 0LD | 1LB |
| D | 1LA | 1LE |
| E | 0LB | 0LF |
| F | 1LD | --- |

## What it does

Phase start `S(m)`: the whole tape is `A> 1 1 1 0 1 0 1^m` (head in A at the left end). Inside a phase the tape is
`T(x, m) = 1 1 1 0 (10)^x 1^m`.

Proved in Lean (`lean/Rules.lean` from `py/rules.py`, `lean/Macro.lean` by hand):

| rule | from | to | steps |
|---|---|---|---|
| `round` | `T(x, m+3)` | `T(x+5, m)` | 6x + 51 |
| `zero` | `T(x, 0)` | `C> (11)^(x+6)` | 4x + 37 |
| `one` | `T(x, 1)` | `C> (11)^(x+7)` | 4x + 41 |
| `restart` | `C> 1 1 R` | `A> 1 1 1 0 1 0 R` | 16 |
| `start` | blank | `S(12)` | 75 |

so (`phase0`, `phase1`): **S(3j) → S(10j+12), S(3j+1) → S(10j+14)**, and (`reaches_S31957652`) the run from blank tape
goes S(12) → S(52) → S(184) → S(624) → S(2092) → S(6984) → S(23292) → S(77652) → S(258852) → S(862852) → S(2876184)
→ S(9587292) → S(31957652), the last at step 168,344,857,095,747 (`py/orbit.py`; the first ones agree with a direct
run). No halt before.

## Halts only if the stack map reaches a small case (8 December 2026)

This machine is one of four holdouts with one table. A stack map phi on the whole tape, proved in Lean for all four
in `holdouts/1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/lean/` (`Stack.lean`, `Twins.lean`, kernel), shows that this
machine halts only if the orbit of phi from its start stack reaches one of a few small uncovered cases. The orbit
stays covered for about 2.34 million steps of phi, no small case halts in a plain scan, and a random model gives
about 9e-14 per event for meeting one. Details in
[that README](../1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/README.md).

**No halt in the first 10^140,359,000 steps (27 December 2026).** Proved in Lean for all four machines of this table, by leaps
over 2^27 epochs of the counter (`long145615` in `holdouts/1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/lean/EpochsRun.lean`; the
last evaluation trusts the compiler). See [that README](../1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/README.md).

**No halt in the first 10^17120 steps by Lean's kernel alone (27 December 2026).** The kernel runs 16,384 epochs of the counter, by the leaps of `Epochs.lean`. About 10 seconds, 2 GB. (`time_kernel145615`, `holdouts/1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/lean/LongKernel.lean`)

## Remnants (lean/Remnant.lean)

When m ≡ 2 (mod 3) two 1s are left after the rounds and the phase leaves a remnant `G(k, c) = 0 (10)^k 1^c`
right of the new ones. Phase starts in general are `P(m, W) = 0^inf A> 1 1 1 0 10 1^m G(k1,c1) G(k2,c2) ... 0^inf`.
After the rounds of the phase (x' = x + 5·⌊m/3⌋; all rules hold with any tape after them), proved with exact step
counts (`phase`, `phase_correct`):

| m mod 3 | next | rule |
|---|---|---|
| 0 | blank: P(2x'+10, []) | `zero` |
| 0 | G(k+1, c) W: P(2x'+11, G(k, c) W) | `zero_r` |
| 0 | G(0, c) W: P(2x'+10+c, W) | `zero_r` |
| 1 | blank: P(2x'+12, []) | `one` |
| 1 | G(k, c) W: the tape *is* T(x'+k+1, c) W (the remnant joins the phase) | `T_join` |
| 2, x' ≥ 8 | blank: P(2x'−4, [G(6, 4)]) | `two_b` |
| 2, x' ≥ 8 | G(k, c+3) W: P(2x', G(k+7, c) W) | `two_c` |
| 2, x' ≥ 8 | last G(k, 0) / G(k, 1): P(2x'−4, [G(6, 2k+4)]) / P(2x'−4, [G(6, 2k+6)]) | `two_0`, `two_1` |
| 2 | x' < 8, before G(k, 2), or before a non-final G(k, 0|1) | **not covered** |

So the m ≡ 2 case of a clean phase is `S(3j+2) → P(10j−2, [G(6, 4)])` for j ≥ 2 (`phase2_clean`).

From blank tape (`orbit_reaches`, `iter`): S(12) at step 75, ..., S(31957652) (phase 12), P(106525498, [G(6,4)])
(phase 13), S(355085028), ... The proved map covers **61,963 phases** (m then has 107,632 bits, the step 215,261
bits); every remnant list on the way has at most one block. Phase 61,964 is m ≡ 2 before `G(75, 2)`, not covered.
Hence (`halt_after`): if the machine halts, it runs more than **2^6953 steps** (`halt_time_kernel`, 2,000 phases
in the kernel) and more than **2^215260** (`halt_time_native`, all 61,963 phases, `native_decide`).
`py/remnant.py check 300` compares the map (phase starts and step counts) with direct runs; `orbit` iterates it.

## Halting

Only F1 halts; F is entered only from E1 (0LF): halts iff `1 E> 1`. None of the proved cases does it.

**The case m ≡ 2 before a remnant with c = 2 is a carry of the stack map (9 December 2026).** In the stack
language of `holdouts/1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/lean/Stack.lean` (tape mirrored, states renamed),
a phase start `P(m, [G(k, c), ...])` is the stack whose level 1 holds the 1s of the phase and whose level 2 is
`(c, k)`; m ≡ 2 before G(k, 2) is level 1 = (2, huge) over the level (2, k), which is phi's *carry*: the head walks
down through every level of two ones, makes a trip or a rebuild at the first other level and comes back. Lean proves
the carry for every size of the counter and every depth (`carry_sound`, kernel), provided each level of two ones it
passes has at least 6 units (5 if the bottom level makes a trip). So the remnant case is proved for every m and every
k ≥ 6 (k ≥ 5 before a trip), and with it the halts-only-if of the previous section covers the whole run. On the real
run: phase 61,964 (m of 107,633 bits, before `G(75, 2)`) is event 132,253 of phi from the stack `[(12, 3)]`, a
carry through the level (2, 75); the next such carries are events 200,824 (level (2, 56)) and 213,911 ((2, 58)).
The orbit of phi stays covered for 1,500,000 events in Lean (compiled evaluation) and about 2.3 million in Python.

What is left are the *small* remnants, k ≤ 5 (and the other small cases of phi). There the formula of the return
would give a level a negative number of 1s; the machine instead runs a smaller phase inside the levels it has just
rebuilt (the nested process seen in the runs from T(10, 2) before G(k, 2): k = 0 → P(26, [G(1,7)]), k = 1 →
P(18, [G(9,1)]), k = 2 → a phase T(17, 4) with no remnant, k = 3 → P(26, [G(0,2), G(4,4)]), k = 4 → P(16, [G(13,1)])).
`py/smallcases.py` (in the stack map's folder) shows: k = 5 follows phi's formulas after all (a level left with
zero 1s; 20,000 random stacks agree), which cuts the model's odds of an uncovered case only threefold; for k ≤ 4
the outcome is linear in the counter but depends on the levels below in a way that is again a run of the machine,
so no finite list of rules closes it. No small case halts in any scan.

**Halting time (9 December 2026, `StackTime.lean` there).** Each step of phi takes at least as many machine steps as
level 1 has units (`phi_time`); adding these up along the orbit (`torbit`, `halt_time145615`): a halt from blank
tape takes more than **2^81352 steps** (`halt_time145615_kernel`, 100,000 events in the kernel) and more than
**2^1221241 steps** (`halt_time145615_native`, 1,500,000 events, `native_decide`, `lean/check_big.sh` there; level 1
then has 1,221,243 bits). The earlier remnant-map bounds were 2^6953 (kernel) and 2^215260 (compiled).

Earlier direct runs (`py/phase_m2.py`): S(14), S(17), S(23), S(26) take more than 3·10^7 steps.

- CTL K = 3..6: halts remain; n-gram CPS 3..7 fails.

## Notes for later

- The case m ≡ 2 before G(k, 2) is phi's carry for k ≥ 6 (above). What would decide the machine is a statement
  about every stack, the small levels included: the nested phases they start are runs of the same machine on the
  levels below, so an induction on the stack, not a longer list of rules.
- The sibling `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` shares states A, B, C and the (10)/(11) sweeps but behaves
  differently (a bouncer with a counter of separators).

## Pages

- [`pages/holdouts/1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---/explainer.html`](../../pages/holdouts/1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---/explainer.html)
- [`pages/holdouts/1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---/proof-status.html`](../../pages/holdouts/1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---`](../1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---/README.md): rename A→D, B→A, C→B, D→C, E→E, F→F and exchange left and right; it is this table started in state B, in a mirror
- [`1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD`](../1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/README.md): rename A→C, B→D, C→F, D→B, E→E, F→A and exchange left and right; it is this table started in state F, in a mirror
- [`1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---`](../1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---/README.md): rename A→B, B→C, C→D, D→A, E→E, F→F and exchange left and right; it is this table started in state D, in a mirror

<!-- end of related machines -->
