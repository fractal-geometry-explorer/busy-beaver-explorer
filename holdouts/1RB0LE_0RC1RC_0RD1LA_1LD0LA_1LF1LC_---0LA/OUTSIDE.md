# What others know about 1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Single-Base Exponential Cascade. Their stated simulation reach: 10^242.8 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting; trigger: EQ; shield: full; hazard: $P(\text{halt}) < 10^{-73}$; $756/756$ entries into $H_{\text{mid}}$ have odd $a_H$.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> We consider the three-parameter configuration family for $a, b, d \ge 0$:
>
> $$
> D_3(a, b, d) := 0^\infty \ \mathrm{D}{>} \ (10)^{a+1} \ (110)^b \ 0 \ 1^d \ 0^\infty,
> $$
>
> and restrict to the $b = 0$ Poincaré section (`HighLevelState`) for $a, d \ge 0$:
>
> $$
> D(a, d) := D_3(a, 0, d) = 0^\infty \ \mathrm{D}{>} \ (10)^{a+1} \ 0 \ 1^d \ 0^\infty.
> $$
>
> For the intermediate family $A(a, k, m)$ (`evalA`), writing $k = 3j + r$ with
> $r \in \lbrace 0, 1, 2 \rbrace$:
>
> $$
> A(a, 3j + r, m) = \begin{cases}
>   D_3(a+1, j, m) & \text{if } r = 2, \\
>   \text{Halt} & \text{if } r = 0 \text{ and } a = 0, \\
>   D_3(a-1, j, m+2) & \text{if } r = 0 \text{ and } a \ge 1, \\
>   D_3(0, j, m) & \text{if } r = 1 \text{ and } a = 0, \\
>   A(a-1, j, m+2j+3) & \text{if } r = 1 \text{ and } a \ge 1.
> \end{cases}
> $$
>
> Whenever $b \ge 1$, $D_3(a, b, d)$ transitions to $A(a, b-1, d+2b+3)$ with $b' \le \lfloor (b-1)/3
> \rfloor < b$. Iterating this drain until $b = 0$ defines $\mathrm{drainB}(a, b, d)$ (`drainB`):
>
> $$
> \mathrm{drainB}(a, b, d) = \begin{cases}
>   D(a, d) & \text{if } b = 0, \\
>   \text{Halt} & \text{if } b \ge 1 \text{ and } A(a, b-1, d+2b+3) = \text{Halt}, \\
>   \mathrm{drainB}(a', b', d') & \text{if } b \ge 1 \text{ and }
>     A(a, b-1, d+2b+3) = D_3(a', b', d').
> \end{cases}
> $$
>
> Starting from $D(0, 7)$ (`highLevelStart`, reached after 66 steps from the blank tape), the
> high-level map $T_{\mathrm{HL}}$ (`highLevelNext`) on $D(a, d)$ is:
>
> $$
> T_{\mathrm{HL}}(D(a, d)) = \begin{cases}
>   \mathrm{drainB}(d+1, 2, 2) & \text{if } a = 0 \text{ and } d \text{ is odd}, \\
>   D(d, 7) & \text{if } a = 0 \text{ and } d \text{ is even}, \\
>   \mathrm{drainB}(a-d-5, d+3, 5) & \text{if } d \text{ is odd and } a \ge d+5, \\
>   \mathrm{drainB}(a-d-2, d+2, 2) & \text{if } d \text{ is even and } a \ge d+3, \\
>   \text{Halt} & \text{otherwise, if } a \text{ is odd}, \\
>   \mathrm{drainB}(0, a, 2) & \text{otherwise, if } a = d+2, \\
>   \mathrm{drainB}(d+4-a, a-1, 3) & \text{otherwise, if } d \text{ is odd}, \\
>   \mathrm{drainB}(a', b', d') & \text{otherwise, if } A(d+1-a, a, 2a+5) = D_3(a', b', d'), \\
>   \text{Halt} & \text{otherwise } (A(d+1-a, a, 2a+5) = \text{Halt}).
> \end{cases}
> $$
>
> ## Hardness
>
> *Hardness class:* Cascade — trigger **EQ**, growth exponential (4-counter $3^n$ cascade), shield
> full (odd-$a_H$ parity shield blocks every `closes_H_mid` halt).
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting; strong `IsDoesNotHalt` candidate.
>
> *Hazard:* $P(\text{halt}) < 10^{-73}$; $756/756$ entries into $H_{\text{mid}}$ have odd $a_H$
>
> *Simulated horizon:* $1.5\times10^{72}$ raw $D$-visits (exact)
>
> *Why it is hard:* shares the exact orbit of `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC` from $D(11,0,1,0)$; busycoq `Eqv_RegularPairs.v`
> proves `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC` ≡ `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 4 longer or further statements are only in the file.

```text
init_reaches_D
    (init []) [target]⊢* (D_cfg 0 0 0 4)
shift_A_left_111
    (k : Nat) (l r : tape) : ((l <+ [111]^k) <{{A}} r) [target]⊢* (l <{{A}} ([110]^k +> r))
shift_D_right_10
    (k : Nat) (l r : tape) : ((l <+ [0]) {{D}}> ([10]^k +> r)) [target]⊢* (((l <+ [01]^k) <+ [0]) {{D}}> r)
shift_D_right_110
    (k : Nat) (l r : tape) : ((l <+ [0]) {{D}}> ([110]^k +> r)) [target]⊢* (((l <+ [111]^k) <+ [0]) {{D}}> r)
shift_A_left_01_with_110
    (k : Nat) (l r : tape) : ((l <+ [01]^k) <{{A}} ([110] +> r)) [target]⊢* (l <{{A}} ([110] +> ([10]^k +> r)))
bounce_A_left_with_110
    (r : tape) : (default <{{A}} ([110] +> r)) [target]⊢⁺ (default {{D}}> ([10]^2 +> r))
drain_A_left_01_with_110
    (a : Nat) (r : tape) : ((default <+ [01]^a) <{{A}} ([110] +> r)) [target]⊢⁺ (default {{D}}> ([10]^(a + 2) +> r))
drain_A_left_111_01_with_110
    (a b : Nat) (r : tape) : (((default <+ [01]^a) <+ [111]^b) <{{A}} ([110] +> r)) [target]⊢⁺ (default {{D}}> ([10]^(a + 2) +> ([110]^b +> r)))
roundtrip_D_110_cap0
    (b d : Nat) (l_0 : tape) : ((l_0 <+ [0]) {{D}}> ([110]^(b + 1) +> ([0] +> ([1]^d +> default)))) [target]⊢⁺ ((l_0 <+ [11]) <{{A}} ([110]^b +> ([0] +> ([1]^(d + 2) +> default))))
closes_of_in_ps
    {c_1 : Cfg (Fin 2) (Fin 6)} {a b c d : Nat} (h₁ : c_1 [target]⊢⁺ D_cfg a b c d) (hc : c <= 1) : StepsToClosed target ps c_1
step_H_mid_a0_m1
    (b : Nat) : ∃ cfg', ((H_mid 0 (b + 1) 1) [target]⊢⁺ cfg') ∧ (step target cfg').isNone
closes_H_mid_a0_m1
    (b : Nat) : StepsToClosed target ps (H_mid 0 (b + 1) 1)
step_H_mid_asucc_m1
    (a b : Nat) : (H_mid (a + 1) (b + 1) 1) [target]⊢⁺ (D_cfg (if a = 0 then 1 else a + 1) (b + 1) 1 5)
closes_H_mid_asucc_m1
    (a b : Nat) : StepsToClosed target ps (H_mid (a + 1) (b + 1) 1)
step_H_mid_m2
    (a b : Nat) : (H_mid a (b + 1) 2) [target]⊢⁺ (D_cfg (a + 2) (b + 1) 1 2)
closes_H_mid_m2
    (a b : Nat) : StepsToClosed target ps (H_mid a (b + 1) 2)
step_H_mid_a0_m3
    (b m : Nat) : ∃ cfg', ((H_mid 0 (b + 1) (m + 3)) [target]⊢⁺ cfg') ∧ (step target cfg').isNone
closes_H_mid_a0_m3
    (b m : Nat) : StepsToClosed target ps (H_mid 0 (b + 1) (m + 3))
step_H_mid_a1_m3_prefix
    (b m : Nat) : (H_mid 1 (b + 1) (m + 3)) [target]⊢⁺ (((default <+ [111]^(b + 3)) <+ [0]) {{D}}> ([1]^(m + 1) +> default))
step_H_mid_a1_m3_0
    (b : Nat) : (H_mid 1 (b + 1) 3) [target]⊢⁺ (D_cfg 2 (b + 2) 1 3)
step_H_mid_a1_m3_1
    (b : Nat) : (H_mid 1 (b + 1) 4) [target]⊢⁺ (D_cfg 1 (b + 3) 1 2)
step_H_mid_a1_m3_succ2
    (b m' : Nat) : (H_mid 1 (b + 1) (m' + 5)) [target]⊢⁺ (D_cfg 2 (b + 3) 0 (m' + 1))
closes_H_mid_a1_m3
    (b m : Nat) : StepsToClosed target ps (H_mid 1 (b + 1) (m + 3))
step_H_mid_asucc2_m3
    (a b m : Nat) : (H_mid (a + 2) (b + 1) (m + 3)) [target]⊢⁺ (H_mid a (b + 3) (m + 1))
closes_H_mid
    (a : Nat) : ∀ b m, StepsToClosed target ps (H_mid a (b + 1) (m + 1))
step_B_mid_bsucc
    (a k b d : Nat) : (B_mid a (k + 1) (b + 1) d) [target]⊢⁺ (B_mid a (k + 2) b (d + 2))
step_B_mid_bsucc_star
    (b : Nat) : ∀ a k d, (B_mid a (k + 1) b d) [target]⊢* (B_mid a (k + 1 + b) 0 (d + 2 * b))
step_B_mid_ksucc2_b0
    (a k d : Nat) : (B_mid a (k + 2) 0 d) [target]⊢⁺ (A_rem a (k + 1) 0 (d + 3))
step_A_rem_ksucc3
    (a k q m : Nat) : (A_rem a (k + 3) q m) [target]⊢⁺ (A_rem a k (q + 1) m)
step_A_rem_k0_qsucc
    (a q m : Nat) : (A_rem a 0 (q + 1) m) [target]⊢⁺ (D_cfg (a + 2) q 1 m)
closes_A_rem_k0_qsucc
    (a q m : Nat) : StepsToClosed target ps (A_rem a 0 (q + 1) m)
step_A_rem_a0_k1
    (q m : Nat) : ∃ cfg', ((A_rem 0 1 q m) [target]⊢⁺ cfg') ∧ (step target cfg').isNone
closes_A_rem_a0_k1
    (q m : Nat) : StepsToClosed target ps (A_rem 0 1 q m)
step_A_rem_asucc_k1_q0
    (a m : Nat) : (A_rem (a + 1) 1 0 m) [target]⊢⁺ (D_cfg (if a = 0 then 1 else a + 1) 0 1 (m + 2))
closes_A_rem_asucc_k1_q0
    (a m : Nat) : StepsToClosed target ps (A_rem (a + 1) 1 0 m)
step_A_rem_asucc_k1_qsucc
    (a q m : Nat) : (A_rem (a + 1) 1 (q + 1) m) [target]⊢⁺ (D_cfg (if a = 0 then 1 else a + 1) (q + 1) 1 (m + 2))
closes_A_rem_asucc_k1_qsucc
    (a q m : Nat) : StepsToClosed target ps (A_rem (a + 1) 1 (q + 1) m)
step_A_rem_a0_k2
    (q m : Nat) : (A_rem 0 2 q m) [target]⊢⁺ (D_cfg 1 q 1 m)
closes_A_rem_a0_k2
    (q m : Nat) : StepsToClosed target ps (A_rem 0 2 q m)
step_A_rem_asucc_k2
    (a q m : Nat) : (A_rem (a + 1) 2 q m) [target]⊢⁺ (B_mid a 2 q m)
step_A_rem_asucc_k2_to_A_rem
    (a q m : Nat) : (A_rem (a + 1) 2 q m) [target]⊢⁺ (A_rem a (q + 1) 0 (m + 2 * q + 3))
closes_A_rem
    (a : Nat) : ∀ k q m, k + q >= 1 -> StepsToClosed target ps (A_rem a k q m)
step_B_mid_a0_k1_b0
    (d : Nat) : (B_mid 0 1 0 d) [target]⊢⁺ (D_cfg 0 0 0 (d + 4))
closes_B_mid_a0_k1_b0
    (d : Nat) : StepsToClosed target ps (B_mid 0 1 0 d)
step_B_mid_a1_k1_b0
    (d : Nat) : ∃ cfg', ((B_mid 1 1 0 d) [target]⊢⁺ cfg') ∧ (step target cfg').isNone
closes_B_mid_a1_k1_b0
    (d : Nat) : StepsToClosed target ps (B_mid 1 1 0 d)
step_B_mid_a2_k1_b0_0
    (B_mid 2 1 0 0) [target]⊢⁺ (D_cfg 1 2 1 2)
step_B_mid_a2_k1_b0_succ
    (d' : Nat) : (B_mid 2 1 0 (d' + 1)) [target]⊢⁺ (D_cfg 2 2 0 (d' + 1))
closes_B_mid_a2_k1_b0
    (d : Nat) : StepsToClosed target ps (B_mid 2 1 0 d)
step_B_mid_asucc3_k1_b0
    (a d : Nat) : (B_mid (a + 3) 1 0 d) [target]⊢⁺ (H_mid a 2 (d + 2))
closes_B_mid_b0
    (k : Nat) : ∀ a d, StepsToClosed target ps (B_mid a (k + 1) 0 d)
closes_B_mid
    (b : Nat) : ∀ a k d, StepsToClosed target ps (B_mid a (k + 1) b d)
step_D_cfg_to_D_mid
    (a : Nat) (r : tape) : (default {{D}}> ([10]^a +> r)) [target]⊢* (((default <+ [01]^a) <+ [0]) {{D}}> r)
step_D_cfg_c1_a0_b0
    (d : Nat) : (D_cfg 0 0 1 d) [target]⊢⁺ (D_cfg 0 0 1 (d + 1))
step_D_cfg_c1_a0_bsucc
    (b' d : Nat) : (D_cfg 0 (b' + 1) 1 d) [target]⊢⁺ (D_cfg 1 b' 1 (d + 2))
step_D_cfg_c1_asucc
    (a' b d : Nat) : (D_cfg (a' + 1) b 1 d) [target]⊢⁺ (B_mid a' 1 b d)
closes_D_cfg_c1
    (a b d : Nat) : StepsToClosed target ps (D_cfg a b 1 d)
step_D_cfg_c0_d1_a0_b0
    (D_cfg 0 0 0 1) [target]⊢⁺ (D_cfg 0 0 0 4)
step_D_cfg_c0_d1_asucc_b0
    (a' : Nat) : (D_cfg (a' + 1) 0 0 1) [target]⊢⁺ (B_mid (a' + 1) 1 0 0)
step_D_cfg_c0_d1_bsucc
    (a b' : Nat) : (D_cfg a (b' + 1) 0 1) [target]⊢⁺ (D_cfg (a + 2) b' 1 3)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 A> 1` | 2 | 1 of 2 cells wrong, 26,744 times | `step_A_rem_a0_k1` |
| `0 0 1 0 1 B> 0 0 0` | 17 | 1 of 7 cells wrong, 7,901 times | `step_B_mid_a1_k1_b0` |
| `0 0 1 1 1 1 0 D> 1 0 0` | 13 | 1 of 9 cells wrong, 11 times | `step_H_mid_a0_m1` |
| `0 0 1 1 1 1 0 D> 1 1 1` | 15 | 1 of 9 cells wrong, once; always the cell 1 to the right | `step_H_mid_a0_m3` |
| `0 0 1 1 1 1 1 1 1 0 D> 1 0 0` | 16 | 1 of 12 cells wrong, 5 times | `step_H_mid_a0_m1` |
| `0 0 1 1 1 1 1 1 1 0 D> 1 1 1` | 18 | 1 of 12 cells wrong, 26 times | `step_H_mid_a0_m3` |
| `0 0 1 1 1 1 1 1 1 1 1 1 0 D> 1 0 0` | 19 | 1 of 15 cells wrong, 4 times | `step_H_mid_a0_m1` |
| `0 0 1 1 1 1 1 1 1 1 1 1 0 D> 1 1 1` | 21 | 1 of 15 cells wrong, once; always the cell 1 to the right | `step_H_mid_a0_m3` |

54 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_RegularPairs.v, line 375](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_RegularPairs.v#L375): `guarded:  c0 -[tm]->* (F,(l,1,r)) -> exists t,l=[0]*>t`
- [verify/Eqv_v3.v, line 8991](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L8991): proved to halt together with `1LB0RE_0LC1LC_0LD1RA_1RD0RA_0RF1RC_---1LD`

## Wiki and community tracker

- Tracker class: Quadratic Mess, listed as a cryptid.
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 40,959 macro steps (200 seconds, 25 December 2026), no halt. The largest number in its state then had 3,786 digits (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^3,783 steps (trusted).
