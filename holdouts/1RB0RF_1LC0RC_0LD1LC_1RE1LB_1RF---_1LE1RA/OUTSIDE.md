# What others know about 1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Outside proof:** nonhalting, by Alex Gu (Coq): https://github.com/ccz181078/busycoq/pull/170 (open). Compiled here on 29 December 2026. The machine was already decided here; see `README.md`.
- **Outside proof:** nonhalting, by Alex Gu (Lean): https://github.com/google-deepmind/cryptids/pull/124 (open). Compiled here on 29 December 2026. Our own proof is from 25 December; see `README.md`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RFHHH_1LE1RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RFHHH_1LE1RA.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Quadratic / Exponential Stack-Ladder. Their stated simulation reach: 10^12.3 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA`.
>
> In the **Quadratic / Exponential Stack-Ladder** family, the machine reduces to a 4-mode (`A`, `B`,
> `C`, `E`) single-zero-separated `1`-run digit-stack system (`encLeft1`, `encRight1`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 5 longer or further statements are only in the file.

```text
init_to_cfg_B
    (init []) [target_tm]⊢⁺ (cfg_B [0] [])
init_reaches_validStack250
    ∃ m L R, ((init []) [target_tm]⊢⁺ evalStackCfg1 m L R) ∧ ValidStack250 m L R
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List ℕ), ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a)
af_walk_right
    (k : ℕ) (L : List ℕ) (r : tape) : ((encLeft1 L) {{A}}> (([1] ^ (2 * k)) +> r)) [target_tm]⊢* ((encLeft1 (List.replicate k 0 ++ L)) {{A}}> r)
c_walk_left
    (k : ℕ) (l r : tape) : ((l <+ ([1] ^ k)) <{{C}} r) [target_tm]⊢* (l <{{C}} (([1] ^ k) +> r))
rule_A_nil
    (L : List ℕ) : (cfg_A L []) [target_tm]⊢⁺ (cfg_B (bumpHead L) [])
rule_A_zero
    (L R : List ℕ) : (cfg_A L (0 :: R)) [target_tm]⊢⁺ (cfg_E (bumpHead (bumpHead L)) R)
rule_A_succ
    (L R : List ℕ) (d : ℕ) : (cfg_A L ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_C (bumpHead L) (d :: R))
rule_B_nil
    (R : List ℕ) : (cfg_B [] R) [target_tm]⊢⁺ (cfg_C [] (bumpHead R))
rule_C_nil
    (R : List ℕ) : (cfg_C [] R) [target_tm]⊢⁺ (cfg_E [0] R)
rule_C_zero
    (L R : List ℕ) : (cfg_C (0 :: L) R) [target_tm]⊢⁺ (cfg_B L (0 :: R))
rule_C_one
    (L R : List ℕ) : (cfg_C (1 :: L) R) [target_tm]⊢⁺ (cfg_E (bumpHead L) (0 :: R))
rule_C_add_two
    (L R : List ℕ) (a : ℕ) : (cfg_C ((a + 2) :: L) R) [target_tm]⊢⁺ (cfg_C (a :: L) (0 :: R))
rule_E_nil
    (L : List ℕ) : ((cfg_E L []) [target_tm]⊢⁺ (cfg_Halt_E_nil L)) ∧ (step target_tm (cfg_Halt_E_nil L)).isNone
rule_E_even
    (L R : List ℕ) (k : ℕ) : (cfg_E L ((2 * k) :: R)) [target_tm]⊢⁺ (cfg_A (List.replicate k 0 ++ bumpHead (bumpHead L)) R)
rule_E_odd
    (L R : List ℕ) (k : ℕ) : (cfg_E L ((2 * k + 1) :: R)) [target_tm]⊢⁺ (cfg_E (List.replicate k 0 ++ bumpHead (bumpHead L)) (bumpHead R))
rule_C_sub_two_all
    (L R : List ℕ) (a k : ℕ) : (cfg_C ((2 * k + a) :: L) R) [target_tm]⊢* (cfg_C (a :: L) (List.replicate k 0 ++ R))
rule_AE_zero_pair
    (L R : List ℕ) (a : ℕ) : (cfg_A (a :: L) (0 :: 0 :: R)) [target_tm]⊢⁺ (cfg_A ((a + 4) :: L) R)
rule_AE_zeros_all
    (L R : List ℕ) (a k : ℕ) : (cfg_A (a :: L) (List.replicate (2 * k) 0 ++ R)) [target_tm]⊢* (cfg_A ((a + 4 * k) :: L) R)
rule_CB_zero_merge
    (L R : List ℕ) (a : ℕ) : (cfg_C (0 :: a :: L) R) [target_tm]⊢⁺ (cfg_C L ((a + 2) :: R))
rule_CB_zeros_all
    (L R : List ℕ) (k : ℕ) : (cfg_C (List.replicate (2 * k) 0 ++ L) R) [target_tm]⊢* (cfg_C L (List.replicate k 2 ++ R))
a_even_round_contract
    (L R : List ℕ) (d j a₁ : ℕ) : (cfg_A ((4 * j) :: a₁ :: L) ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_C ((4 * j + a₁ + 4) :: L) (d :: R))
quadratic_round_step
    (R : List ℕ) (d k : ℕ) : (cfg_C [] (4 :: List.replicate (2 * k) 0 ++ (d + 2) :: R)) [target_tm]⊢⁺ (cfg_C [] (4 :: List.replicate (2 * (k + 1)) 0 ++ d :: R))
quadratic_round_loop
    (R : List ℕ) (d k n : ℕ) : (cfg_C [] (4 :: List.replicate (2 * k) 0 ++ (d + 2 * n) :: R)) [target_tm]⊢* (cfg_C [] (4 :: List.replicate (2 * (k + n)) 0 ++ d :: R))
c_even_pair_sweep
    (L R : List ℕ) (v0 v1 : ℕ) : (cfg_C ((2 * v0) :: (2 * v1) :: L) R) [target_tm]⊢⁺ (cfg_C L ((2 * v1 + 2) :: List.replicate v0 0 ++ R))
c_two_zero_pair
    (L R : List ℕ) : (cfg_C (2 :: 0 :: L) R) [target_tm]⊢⁺ (cfg_C L (2 :: 0 :: R))
c_even_single_to_B
    (R : List ℕ) (v0 : ℕ) : (cfg_C [2 * v0] R) [target_tm]⊢⁺ (cfg_B [] (0 :: List.replicate v0 0 ++ R))
a_odd_zeros_sweep
    (L R : List ℕ) (b a0 k : ℕ) : (cfg_A (a0 :: L) (List.replicate (2 * k + 1) 0 ++ (2 * b) :: R)) [target_tm]⊢⁺ (cfg_A (List.replicate b 0 ++ (a0 + 4 * k + 4) :: L) R)
a_even_zeros_end
    (L : List ℕ) (a0 k : ℕ) : (cfg_A (a0 :: L) (List.replicate (2 * k) 0)) [target_tm]⊢⁺ (cfg_C L [a0 + 4 * k + 2])
a_mid_stack_bounce
    (L rest : List ℕ) (d k a₁ : ℕ) : (cfg_A (0 :: a₁ :: L) (List.replicate (2 * k) 0 ++ (d + 2) :: rest)) [target_tm]⊢⁺ (cfg_C ((4 * k + a₁ + 4) :: L) (d :: rest))
two_round_to_B
    (R : List ℕ) (d k : ℕ) : (cfg_C [] (2 :: List.replicate (2 * k) 0 ++ (d + 2) :: R)) [target_tm]⊢⁺ (cfg_B [] (0 :: List.replicate (2 * k + 3) 0 ++ d :: R))
mod4_zero_round_step
    (R : List ℕ) (d k p : ℕ) : (cfg_C [] ((4 * (p + 1)) :: List.replicate (2 * k) 0 ++ (d + 2) :: R)) [target_tm]⊢⁺ (cfg_C [] (4 :: List.replicate p 2 ++ List.replicate (2 * (k + 1)) 0 ++ d :: R))
mod4_two_succ_round_to_B
    (R : List ℕ) (d k q : ℕ) : (cfg_C [] ((4 * (q + 1) + 2) :: List.replicate (2 * k) 0 ++ (d + 2) :: R)) [target_tm]⊢⁺ (cfg_B [] (0 :: 0 :: List.replicate (q + 1) 2 ++ List.replicate (2 * (k + 1)) 0 ++ d :: R))
d_sweep_twos
    (L : List ℕ) (k j : ℕ) : (cfg_E (0 :: zeroTwoRun j L) (5 :: List.replicate k 4)) [target_tm]⊢⁺ (cfg_A (2 :: zeroTwoRun (j + k + 1) L) [])
c_sweep_zeroTwoRun
    (L R : List ℕ) (k : ℕ) : (cfg_C (zeroTwoRun k L) R) [target_tm]⊢* (cfg_C L (List.replicate k 4 ++ R))
c_sweep_twos
    (L : List ℕ) (k : ℕ) : (cfg_A (2 :: zeroTwoRun k L) []) [target_tm]⊢⁺ (cfg_C L (List.replicate (k + 1) 4))
round_DC_self_heal_twos
    (L : List ℕ) (m a : ℕ) : (cfg_E (a :: L) (3 :: List.replicate (m + 1) 4)) [target_tm]⊢⁺ (cfg_C ((a + 2) :: L) (List.replicate (m + 2) 4))
c_sweep_zero_twos_growth
    (L : List ℕ) (k x a : ℕ) : (cfg_E (a :: L) ((2 * (x + 2) + 1) :: List.replicate (k + 1) 4)) [target_tm]⊢⁺ (cfg_C (0 :: (List.replicate x 0 ++ ((a + 2) :: L))) (List.replicate (k + 2) 4))
round_DC_stage1_zero_twos_to_six
    (L : List ℕ) (d k a : ℕ) : (cfg_E (a :: L) ((2 * (d + 1) + 1) :: 0 :: List.replicate (k + 1) 4)) [target_tm]⊢⁺ (cfg_C (List.replicate d 0 ++ ((a + 2) :: L)) (6 :: List.replicate (k + 1) 4))
round_DC_grow_twos_shield
    (L : List ℕ) (k a : ℕ) : (cfg_E (a :: L) (7 :: List.replicate (k + 1) 4)) [target_tm]⊢⁺ (cfg_C ((a + 2) :: L) (2 :: List.replicate (k + 2) 4))
a_peel_zero_even_pair
    (L R : List ℕ) (b a0 : ℕ) : (cfg_A (a0 :: L) (0 :: (2 * b) :: R)) [target_tm]⊢⁺ (cfg_A (List.replicate b 0 ++ (a0 + 4) :: L) R)
e_sweep_safe_of_bottom_twos
    (m k : ℕ) : (cfg_C [] (2 :: List.replicate (2 * m) 0 ++ List.replicate (k + 1) 4)) [target_tm]⊢⁺ (cfg_B [] (0 :: List.replicate (2 * m + 3) 0 ++ 2 :: List.replicate k 4))
e_sweep_preserve_bottom_twos
    (d m k : ℕ) : (cfg_C [] (2 :: List.replicate (2 * m) 0 ++ (d + 2) :: List.replicate (k + 1) 4)) [target_tm]⊢⁺ (cfg_B [] (0 :: List.replicate (2 * m + 3) 0 ++ d :: List.replicate (k + 1) 4))
a_sweep_bottom_pos_safe
    (L : List ℕ) (d a0 : ℕ) : (∃ L' R', ((cfg_A (a0 :: L) [d + 1]) [target_tm]⊢⁺ (cfg_C L' R')) ∧ ValidStack250 .C L' R') ∧ (∃ m' L' R', ((cfg_A (a0 :: L) [0, d + 1]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ ValidStack250 m' L' R' ∧ ¬(m' = .E ∧ R' = []))
a_peel_zeroEvenPairs_all
    {P : List ℕ} (hP : ZeroEvenPairs P) {L : List ℕ} (hL : EvenNonEmptyList L) (R : List ℕ) : ∃ L', EvenNonEmptyList L' ∧ ((cfg_A (0 :: L) (P ++ R)) [target_tm]⊢* (cfg_A (0 :: L') R))
c_drain_evenList_pair
    {L : List ℕ} (hL : EvenList L) : (∀ (d : ℕ) (R : List ℕ), ∃ R_out, R_out ≠ [] ∧ ((cfg_C L (d :: R)) [target_tm]⊢⁺ (cfg_E [0] (R_out ++ R)))) ∧ (∀ (R : List ℕ), ∃ R_out, R_out ≠ [] ∧ ((cfg_C (0 :: L) R) [target_tm]⊢⁺ (cfg_E [0] (R_out ++ R))))
a_barrier_bounce_and_drain
    (R_shield : List ℕ) (d : ℕ) {L : List ℕ} (hL : EvenNonEmptyList L) : ∃ R_prefix, R_prefix ≠ [] ∧ ((cfg_A (0 :: L) ((d + 2) :: R_shield)) [target_tm]⊢⁺ (cfg_E [0] (R_prefix ++ d :: R_shield)))
full_round_zeroEvenPairs_barrier_preserves_shield
    {P : List ℕ} (hP : ZeroEvenPairs P) (d k : ℕ) : (∃ R_prefix, R_prefix ≠ [] ∧ ((cfg_A (0 :: zeroTwoRun (k + 1) []) (P ++ (d + 2) :: List.replicate (k + 1) 4)) [target_tm]⊢⁺ (cfg_E [0] (R_prefix ++ d :: List.replicate (k + 1) 4)))) ∧ (∃ R_prefix, R_prefix ≠ [] ∧ ((cfg_C [] (2 :: (P ++ (d + 2) :: List.replicate (k + 1) 4))) [target_tm]⊢⁺ (cfg_E [0] (R_prefix ++ d :: List.replicate (k + 1) 4)))) ∧ ((cfg_C [] (2 :: List.replicate (2 * k) 0 ++ (d + 2) :: List.replicate (k + 1) 4)) [target_tm]⊢⁺ (cfg_E [0] (1 :: List.replicate (2 * k + 3) 0 ++ d :: List.replicate (k + 1) 4)))
e_sweep_evenPosPrefix
    {P : List ℕ} (hP : EvenPosPrefix P) (L R_tail : List ℕ) : ∃ L_prefix, (cfg_E (0 :: L) (bumpHead (P ++ R_tail))) [target_tm]⊢* (cfg_E (0 :: (L_prefix ++ L)) (bumpHead R_tail))
d_sweep_evenPosPrefix_all
    {P : List ℕ} (hP : EvenPosPrefix P) (L : List ℕ) (k : ℕ) : ∃ L_prefix, ((cfg_E (0 :: L) (bumpHead (P ++ 4 :: List.replicate k 4))) [target_tm]⊢⁺ (cfg_A (2 :: zeroTwoRun (k + 1) (L_prefix ++ L)) [])) ∧ ((cfg_E (0 :: L) (bumpHead (P ++ 4 :: List.replicate k 4))) [target_tm]⊢⁺ (cfg_C (L_prefix ++ L) (List.replicate (k + 2) 4)))
e_sweep_evenPosPrefix_evenList
    {P : List ℕ} (hP : EvenPosPrefix P) (L R_tail : List ℕ) : ∃ L_prefix, EvenList L_prefix ∧ ((cfg_E (0 :: L) (bumpHead (P ++ R_tail))) [target_tm]⊢* (cfg_E (0 :: (L_prefix ++ L)) (bumpHead R_tail)))
c_drain_evenNonEmptyList_shield
    (R_shield : List ℕ) {L : List ℕ} (hL : EvenNonEmptyList L) : ∃ R_prefix, R_prefix ≠ [] ∧ ((cfg_C L R_shield) [target_tm]⊢⁺ (cfg_E [0] (R_prefix ++ R_shield))) ∧ ValidStack250 .E [0] (R_prefix ++ R_shield)
full_round_DC_self_heal_and_drain
    {P : List ℕ} (hP : EvenPosPrefix P) (k : ℕ) : ∃ R_prefix, R_prefix ≠ [] ∧ ((cfg_E [0] (bumpHead (P ++ 2 :: List.replicate (k + 1) 4))) [target_tm]⊢⁺ (cfg_E [0] (R_prefix ++ List.replicate (k + 2) 4))) ∧ ValidStack250 .E [0] (R_prefix ++ List.replicate (k + 2) 4)
full_round_DC_direct_growth_and_drain
    {P : List ℕ} (hP : EvenPosPrefix P) (k x : ℕ) : ∃ R_prefix, R_prefix ≠ [] ∧ ((cfg_E [0] (bumpHead (P ++ (2 * (x + 2)) :: List.replicate (k + 1) 4))) [target_tm]⊢⁺ (cfg_E [0] (R_prefix ++ List.replicate (k + 2) 4))) ∧ ValidStack250 .E [0] (R_prefix ++ List.replicate (k + 2) 4)
multi_round_quadratic_barrier_shield_loop
    (d m n k : ℕ) : (((cfg_C [] (4 :: List.replicate (2 * m) 0 ++ (d + 2 * (n + 1)) :: List.replicate (k + 1) 4)) [target_tm]⊢⁺ (cfg_C [] (4 :: List.replicate (2 * (m + n + 1)) 0 ++ d :: List.replicate (k + 1) 4))) ∧ ValidStack250 .C [] (4 :: List.replicate (2 * (m + n + 1)) 0 ++ d :: List.replicate (k + 1) 4)) ∧ (((cfg_C [] (2 :: List.replicate (2 * m) 0 ++ List.replicate (k + 1) 4)) [target_tm]⊢⁺ (cfg_E [0] (1 :: List.replicate (2 * m + 3) 0 ++ 2 :: List.replicate k 4))) ∧ ValidStack250 .E [0] (1 :: List.replicate (2 * m + 3) 0 ++ 2 :: List.replicate k 4))
a_zero_bottom_halts
    (L : List ℕ) : ((cfg_A L [0]) [target_tm]⊢⁺ (cfg_Halt_E_nil (bumpHead (bumpHead L)))) ∧ (step target_tm (cfg_Halt_E_nil (bumpHead (bumpHead L)))).isNone
d_even_zero_bottom_halts
    (k : ℕ) (L : List ℕ) : ((cfg_E L [2 * k, 0]) [target_tm]⊢⁺ (cfg_Halt_E_nil (bumpHead (bumpHead (List.replicate k 0 ++ bumpHead (bumpHead L)))))) ∧ (step target_tm (cfg_Halt_E_nil (bumpHead (bumpHead (List.replicate k 0 ++ bumpHead (bumpHead L)))))).isNone ∧ ValidStack250 .E L [2 * k, 0]
e_even_zero_bottom_halts
    (k : ℕ) (L : List ℕ) : ((cfg_E L [2 * k, 0]) [target_tm]⊢⁺ (cfg_Halt_E_nil (bumpHead (bumpHead (List.replicate k 0 ++ bumpHead (bumpHead L)))))) ∧ (step target_tm (cfg_Halt_E_nil (bumpHead (bumpHead (List.replicate k 0 ++ bumpHead (bumpHead L)))))).isNone ∧ ValidStack250 .E L [2 * k, 0]
counterexample_A_two_erodes_and_halts
    ((cfg_A [01] [2]) [target_tm]⊢⁺ (cfg_Halt_E_nil [8])) ∧ (step target_tm (cfg_Halt_E_nil [8])).isNone ∧ ValidStack250 .A [01] [2]
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z :: R)))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `E> 0 0` | 2 | 1 of 1 cells wrong, 21,434,070 times | `rule_E_nil` |
| `A> 0 1 0 0` | 6 | 1 of 3 cells wrong, 21,366,780 times | `a_zero_bottom_halts` |
| `E> 0 1 0 1 0 0` | 8 | 1 of 5 cells wrong, 21,356,015 times | `d_even_zero_bottom_halts`, `e_even_zero_bottom_halts` |
| `E> 0 1 1 1 0 1 0 0` | 10 | 1 of 7 cells wrong, 28 times | `d_even_zero_bottom_halts`, `e_even_zero_bottom_halts` |
| `E> 0 1 1 1 1 1 0 1 0 0` | 12 | 1 of 9 cells wrong, 10,506 times | `d_even_zero_bottom_halts`, `e_even_zero_bottom_halts` |
| `0 1 1 0 1 A> 0 1 1 1 0 0` | 42 | 2 of 10 cells wrong, 30 times | `counterexample_A_two_erodes_and_halts` |
| `E> 0 1 1 1 1 1 1 1 0 1 0 0` | 14 | 1 of 11 cells wrong, 14 times | `d_even_zero_bottom_halts`, `e_even_zero_bottom_halts` |
| `E> 0 1 1 1 1 1 1 1 1 1 0 1 0 0` | 16 | 1 of 13 cells wrong, 193 times | `d_even_zero_bottom_halts`, `e_even_zero_bottom_halts` |

2 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Chaotic Ack-like Bell.
- Newer tracker: A transfer (a,b) to (a+2,b-2) plus an outer doubling map.
- Tracker: simulated to: 2.4e14 steps

## Used here

- DeepMind's map ran here for 503,316,479 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^14.3 steps (trusted).
