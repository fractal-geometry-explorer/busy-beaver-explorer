# 1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA

bbchallenge id 165234. One of the six-state holdouts whose halting from blank tape is open (group G10). Family: **two-region bouncer with a Collatz-like reset**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LF |
| B | 1LC | 1RA |
| C | 0RE | 0RD |
| D | --- | 1LE |
| E | 1LF | 1RC |
| F | 1LC | 1LA |

## What it does

At the moments the head, in state A, stands on the blank cell right of the tape, the tape is `(10)^x 1^y` (y odd).
One sweep (left to the pairs and back) removes two pairs and adds six 1s:

    (10)^(x+2) 1^(2y+1) A>   --8y+18 steps-->   (10)^x 1^(2y+7) A>

When the pairs run out the tape is a solid block `Z(t) = 1^t A>` (x even: t = y + 3x; x odd: t = y + 3x + 2), and
a reset follows:

- `t = 2k+6` even: one pass gives `(10)^(k+1) 1^7`, and the sweeps run again.
- `t = 2k+7` odd: the head makes `C> 0 1^(t+7)` at the left end and runs **doubling rounds**. Write
  `R(a,c) = C> 0 1 (01)^a 1^c` and `I(m,i,c) = 1 (01)^m A> 0 1 (01)^(2i) 1^c`. A round starts
  `R(a+1, c+2) -> I(a, 0, c+2)`; each step moves a pair across, `I(m+1, i, c+2) -> I(m, i+1, c)`; a full round ends
  `I(0, i, c+4) -> R(2i+4, c)`, so the left block goes 0, 2, 6, 14, 30, ... pairs (`2^(r+1) - 2` after r rounds).
  The last round ends in one of: `R(a+1, 1)` **halts** (D reads blank tape); `I(m+1, i, 1) -> (10)^m 1^(4i+5)` (back
  to the bouncer); `I(0, i, 1) -> Z(4i+4)`; `I(0, i, 3) -> R(2i+3, 0) -> C> 0 1^(4i+10)`, the rounds start over (this
  happens for t = H_j - 2 and at most once).

Following the counts, an odd block halts iff `t + 2s + 11 = 2^(s+3)` for some s, i.e.
`t = H_j = 2^(j+1) - 2j - 7` (3, 17, 47, 109, 235, 489, 999, ...). From blank tape (= Z(0)):
`Z(0) -> Z(19) -> Z(44) -> 67 -> 99 -> 115 -> 190 -> 288 -> 433 -> 478 -> 720 -> 1081 -> 1572 -> 2359 -> 3236 -> ...`

## The map F, in full

F takes the length t of a solid block `1^t A>` (written Z(t)) to the length of the next solid block, or says the machine halts.

- t even, t >= 6: F(t) = 3t/2 + 1 if 4 divides t, else 3t/2 + 3.
- t odd, t >= 7: start with a = 1, d = (t + 3)/2 and repeat:
  - d = 0: the machine halts;
  - d < a: F(t) = S(a - 1 - d, 2d + 2), where S(x, y) = 2y + 1 + 3x for x even and 2y + 3 + 3x for x odd;
  - d = a: F(t) = 4a + 4;
  - d = a + 1: restart the loop from a = 1, d = 2a + 3 (the state `rs` in Lean);
  - otherwise a <- 2a + 3, d <- d - a - 2 (with the old a).
- Small cases: F(0) = F(1) = 19, F(2) = 6, F(4) = 7, F(5) = 20, Z(3) halts.

Examples: F(44) = 67; for t = 67, (a, d) = (1, 35), (5, 32), (13, 25), (29, 10), so F(67) = S(18, 22) = 99; for t = 17,
(1, 10), (5, 7), (13, 0): halt. In Lean: `F`, `chainF`, `sweepv` in `lean/Reset.lean`; `F_sem` proves it for every t.
The explainer page has a calculator for F.

## The recursion in rule form

As the bbchallenge wiki writes Antihydra's: exact tapes, then rules with exact step counts. The families are the
configurations of `lean/Reset.lean` (0^∞ on both sides, the head reads the cell after S>):

    Z(t)       := 0^∞ 1^t A> 0^∞                       (Z(0) is blank tape)
    W(x, y)    := 0^∞ (10)^x 1^y A> 0^∞                (W(0, y) = Z(y))
    R(a, c)    := 0^∞ C> 0 1 (01)^a 1^c 0^∞
    I(m, i, c) := 0^∞ 1 (01)^m A> 0 1 (0101)^i 1^c 0^∞

    start              Z(0)                --344-->        Z(19)              (then Z(19) -> Z(44) by the rows below)
    small blocks       Z(1), Z(2), Z(4), Z(5)  --338, 28, 32, 291-->  Z(19), Z(6), Z(7), Z(20)
    halt, small        Z(3)                --125-->        HALT
    sweep              W(x+2, 2y+1)        --8y+18-->      W(x, 2y+7)
    last sweep         W(1, 2y+1)          --8y+18-->      Z(2y+6)
    even reset         Z(2k+6)             --4k+36-->      W(k+1, 7)
    odd reset          Z(2k+7)             --12k+69-->     R(0, 2k+13)
    first round        R(0, c+2)           --12-->         R(2, c)
    round begins       R(a+1, c+2)         --2a+8-->       I(a, 0, c+2)
    pair moves         I(m+1, i, c+2)      --8i+6-->       I(m, i+1, c)
    round ends         I(0, i, c+4)        --16i+20-->     R(2i+4, c)
    round ends, short  I(0, i, 3)          --16i+20-->     R(2i+3, 0)
    restart            R(a+1, 0)           --6a+15-->      R(0, 2a+5)
    halt               R(a+1, 1)           --2a+6-->       HALT               (D reads 0)
    to the bouncer     I(m+1, i, 1)        --12i+10-->     W(m, 4i+5)
    to a block         I(0, i, 1)          --12i+10-->     Z(4i+4)

The halt rows count the halting transition. Every row is a Lean theorem with its step count (`steps n c = some c'`
in `lean/Reset.lean`: `z0`..`z5`, `w_sweep`, `w_sweep1`, `z_even`, `z_odd`, `r_zero`, `r_int`, `i_step`, `i_fin`,
`i_fin3`, `r_restart`, `r_halt`, `i_end1`, `i_fin1`, restating the leaf rules of `lean/Leaves.lean`). F is these rows
chained (`w_to_z`, `i_iter`, `chain_sem`) and `halts_iff_H` is about F; the number of steps of one F step is not
stated in Lean. `py/exact.py` checks every row against direct simulation: 11,660 configurations (31 halting) and the
3,998 configurations the rows predict in the first 10^7 steps from blank tape. Example: Z(17) halts after
129 + 12 + (10 + 6 + 36) + (18 + 6 + 14 + 22 + 30 + 38 + 100) + 32 = 453 steps, as direct simulation gives. The
bbchallenge wiki page (from Marco Dos Santos's paper) uses `C(a, b) = 0^∞ E> (10)^a 1^b 0^∞`, which is R(a, b-1) one
step later.

## What is proved (Lean, kernel unless said otherwise)

- `lean/Leaves.lean` (written by `py/gen_reset.py` with `bbtools.symtm.prove`): the 13 leaf rules above, for all
  parameter values.
- `lean/Reset.lean` (by hand): the rules restated on the configurations `Zc`, `Wc`, `Rc`, `Ic`; the inductions
  (`i_iter`: j steps of a round, `w_to_z`: all sweeps, `chain_sem`: all rounds); the blocks t <= 5 by evaluation;
  the map `F` on states `z t` (= `1^t A>`) and `rs d` (= `C> 0 1^(2d+4)`, a restart) with `F_sem`: `F s = some s'`
  means the machine goes from s to s' (at least one step), `F s = none` means it halts from s. Then
  - `halts_iff : HaltsFromBlank ↔ ∃ n, orbitFrom (.z 0) n = none`, and `halts_iff_44` for the orbit of `z 44`;
  - `F_none_iff`: `F s = none ↔ InH s`, with `InH (z t) := ∃ s, t + 2s + 11 = 2^(s+3)` and
    `InH (rs d) := ∃ s, d + s + 4 = 2^(s+2)`;
  - **`halts_iff_H : HaltsFromBlank ↔ ∃ n s, orbitFrom (.z 44) n = some s ∧ InH s`**.
  Axioms: propext, Classical.choice, Quot.sound only.
- `lean/Orbit.lean`: no halting state in the first 300 resets of the orbit of 44 (kernel), 10,000 (`native_decide`).
- `lean/ClosedMap.lean` (27 December 2026): **one reset in closed form**, `G t` for t >= 6 (restarts followed):
  - t even: `G t = 3t/2 + 1 + 2 (t/2 mod 2)`;
  - t odd: with `e = (t + 11)/2`, `s` least with `e + s + 2 <= 2^(s+3)`, `P = e + s`, `B = 2^(s+2)`: halt if `P = B`;
    `6B + s - 5 + 2 (s mod 2)` if `P = 2B - 2` (restart); else `P + 2B - 7 + 2 (P mod 2)`.

  The loop of `F` is summed up in `chain_last`; `G_sem`, `G_grows` (t always grows),
  **`halts_iff_G : HaltsFromBlank ↔ ∃ n, iterG n 44 = none`**, and `even_long`: the reset of an even block takes at least
  `12 floor((t-4)/4)^2` steps. `py/closed_map.py check 200000` compares `G` with `F`.
- `lean/ClosedLong.lean` (`lean/check_long.sh`, `native_decide`, 5 minutes): 2,500,000 resets, **no halt in the first
  10^585,000 steps** (t then has 972,351 bits).
- **Many resets at once: no halt in the first 10^20,000,000 steps (27 December 2026, `lean/Walk.lean`, `lean/WalkRun.lean`).** Next to t the number
  y = 2^(s+2) is kept. While 2y < t < 4y a reset is one affine map of (t, y), chosen by t mod 4, and above 4y the number y is doubled. So the last digits
  and the leading digits of t decide many resets, and these together are again one affine map (`tools/lean/TM/EndsWalk.lean`). The machine can halt only from blocks a little
  longer than 4y, and there the comparison is made on the exact numbers. `native_decide` with compiled code, 32 minutes (`lean/check_walk.sh`).
- **No halt in the first 10^15300 steps by Lean's kernel alone (27 December 2026).** The kernel runs 65,537 resets from the block `1^44` (`kG` is `G` written for the kernel). About 1 minute, 3 GB. (`long_run`, `lean/LongKernel.lean`)
- `lean/Rules.lean`: the round-1 sweep rules (`rule0`, `rule1`) from `bbtools.cycles`.

## Status

**Open, Collatz-like**, now as a theorem: the machine halts iff one explicit orbit of a computable map hits the
sparse set H. Heuristically it does not (one halting value per doubling band, the orbit grows about 1.3x per reset).
Proving that the orbit misses H for ever is a number-theory question of Collatz type; no invariant (mod anything)
is known that would exclude it.

## Evidence and checks

- `py/lean_map.py N NSIM`: the map F of Lean transcribed; compared with the first-round fitted map (`py/m2map.py`)
  and with the closed form of H for t < N, and with direct simulation from Z(t) for t < NSIM (no mismatch for
  N = 100,000, NSIM = 300).
- `py/check_map.py N`: the fitted map against direct simulation.

## Few block lengths lead to a halt (27 December 2026)

**Lean (`few`, `few_halt`, `lean/Few.lean`, kernel).** For all m and R: at most **2(m + 2R)(2^(R+1) − 1)** of the lengths t with
6 ≤ t < 2^m halt within R + 1 resets. From every other block 1^t A> the machine runs on for more than R steps. For example, m = 1,000,000 is
about the size of the block after 2,500,000 resets (972,351 bits). Of the lengths below 2^1,000,000 fewer than one in 10^30,000 halts within 900,000
resets.

**Why.** Leave out the restarts, which are one length for each last round s. Then at most two lengths have the same next length.

* Two even lengths never do (`even_inj`): t = 4k goes to 6k + 1, and t = 4k + 2 to 6k + 6.
* Two odd lengths never do (`odd_inj`): with B = 2^(s+2), an odd length that stops in round s goes to a length between 3B − 6 and 4B − 8, or restarts.
  These ranges do not overlap for different s.

So the number of lengths that halt after exactly i resets at most doubles with i. A reset makes the block less than four times longer (`G_lt`), and below 2^m there are at
most 2m halts and restarts to begin with (`mem_specials`).

**Counts** (`py/few.py`). Halting lengths t in [2^k, 2^(k+1)) for k = 3, …, 15, each followed until it is 2^30 times larger: 2, 7, 4, 8, 4, 4,
4, 5, 11, 13, 12, 9, 16. The last range has 32,768 lengths. This counts lengths. It does not say anything about the one block of the real run,
so the machine stays open.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA/lean/check.sh      # about 35 s
cd holdouts/1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA/py && python3 lean_map.py 100000 300 && python3 m2map.py 44 30
python3 py/gen_reset.py > lean/Leaves.lean        # regenerate the leaf rules (from the folder)
python3 py/few.py                                 # halting lengths against the bound of lean/Few.lean (7 s, from the folder)
python3 py/exact.py                               # the rule table and its step counts against direct simulation (from the folder)
```

## Pages

- [`pages/holdouts/1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA/explainer.html`](../../pages/holdouts/1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA/explainer.html)
- [`pages/holdouts/1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA/proof-status.html`](../../pages/holdouts/1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA/proof-status.html)
