# What others know about 1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Outside proof:** nonhalting, by Alex Gu (Coq): https://github.com/ccz181078/busycoq/pull/170 (open). Compiled here on 29 December 2026. The machine was already decided here; see `README.md`.
- **Outside proof:** nonhalting, by Alex Gu (Lean): https://github.com/google-deepmind/cryptids/pull/124 (open). Compiled here on 29 December 2026. Our own proof is from 25 December; see `README.md`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LC_1LAHHH_1LD0LA_1RE0LE_0RF1RE_1LB1RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LC_1LAHHH_1LD0LA_1RE0LE_0RF1RE_1LB1RD.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Quadratic / Exponential Stack-Ladder. Their stated simulation reach: 10^12.4 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD`.
>
> E1 sibling of `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA` in the Stack-Ladder family
> (`B`/`C`/`D`/`E`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 4 longer or further statements are only in the file.

```text
init_to_cfg_B
    (init []) [target_tm]⊢⁺ (cfg_B [0] [])
init_reaches_validStack675
    ∃ m L R, ((init []) [target_tm]⊢⁺ evalStackCfg1 m L R) ∧ ValidStack675 m L R
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List ℕ), ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a)
ca_walk_left
    (k : ℕ) (l : tape) (R : List ℕ) : ((l <+ ([1] ^ (2 * k))) <{{C}} (encRight1 R)) [target_tm]⊢* (l <{{C}} (encRight1 (List.replicate k 0 ++ R)))
e_walk_right
    (k : ℕ) (l r : tape) : (l {{E}}> (([1] ^ k) +> r)) [target_tm]⊢* ((l <+ ([1] ^ k)) {{E}}> r)
rule_B_nil
    (R : List ℕ) : ((cfg_B [] R) [target_tm]⊢⁺ (cfg_Halt_B_nil R)) ∧ (step target_tm (cfg_Halt_B_nil R)).isNone
rule_B_even
    (L R : List ℕ) (k : ℕ) : (cfg_B ((2 * k) :: L) R) [target_tm]⊢⁺ (cfg_C L (List.replicate k 0 ++ bumpHead (bumpHead R)))
rule_B_odd
    (L R : List ℕ) (k : ℕ) : (cfg_B ((2 * k + 1) :: L) R) [target_tm]⊢⁺ (cfg_B (bumpHead L) (List.replicate k 0 ++ bumpHead (bumpHead R)))
rule_C_nil
    (R : List ℕ) : (cfg_C [] R) [target_tm]⊢⁺ (cfg_D [] (bumpHead R))
rule_C_zero
    (L R : List ℕ) : (cfg_C (0 :: L) R) [target_tm]⊢⁺ (cfg_B L (bumpHead (bumpHead R)))
rule_C_succ
    (L R : List ℕ) (a : ℕ) : (cfg_C ((a + 1) :: L) R) [target_tm]⊢⁺ (cfg_E (a :: L) (bumpHead R))
rule_D_nil
    (L : List ℕ) : (cfg_D L []) [target_tm]⊢⁺ (cfg_E (bumpHead L) [])
rule_E_nil
    (L : List ℕ) : (cfg_E L []) [target_tm]⊢⁺ (cfg_B L [0])
rule_E_zero
    (L R : List ℕ) : (cfg_E L (0 :: R)) [target_tm]⊢⁺ (cfg_D (0 :: L) R)
rule_E_one
    (L R : List ℕ) : (cfg_E L (1 :: R)) [target_tm]⊢⁺ (cfg_B (0 :: L) (bumpHead R))
rule_E_add_two
    (L R : List ℕ) (d : ℕ) : (cfg_E L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_E (0 :: L) (d :: R))
rule_E_sub_two_all
    (L R : List ℕ) (d k : ℕ) : (cfg_E L ((2 * k + d) :: R)) [target_tm]⊢* (cfg_E (List.replicate k 0 ++ L) (d :: R))
rule_CB_zero_pair
    (L R : List ℕ) (d : ℕ) : (cfg_C (0 :: 0 :: L) (d :: R)) [target_tm]⊢⁺ (cfg_C L ((d + 4) :: R))
rule_CB_zeros_all
    (L R : List ℕ) (d k : ℕ) : (cfg_C (List.replicate (2 * k) 0 ++ L) (d :: R)) [target_tm]⊢* (cfg_C L ((d + 4 * k) :: R))
rule_ED_zero_merge
    (L R : List ℕ) (d : ℕ) : (cfg_E L (0 :: d :: R)) [target_tm]⊢⁺ (cfg_E ((d + 2) :: L) R)
rule_ED_zeros_all
    (L R : List ℕ) (k : ℕ) : (cfg_E L (List.replicate (2 * k) 0 ++ R)) [target_tm]⊢* (cfg_E (List.replicate k 2 ++ L) R)
c_even_round_contract
    (L R : List ℕ) (a j d₁ : ℕ) : (cfg_C ((a + 2) :: L) ((4 * j) :: d₁ :: R)) [target_tm]⊢⁺ (cfg_E (a :: L) ((4 * j + d₁ + 4) :: R))
quadratic_round_step
    (L : List ℕ) (a k : ℕ) : (cfg_E (4 :: List.replicate (2 * k) 0 ++ (a + 2) :: L) []) [target_tm]⊢⁺ (cfg_E (4 :: List.replicate (2 * (k + 1)) 0 ++ a :: L) [])
quadratic_round_loop
    (L : List ℕ) (a k n : ℕ) : (cfg_E (4 :: List.replicate (2 * k) 0 ++ (a + 2 * n) :: L) []) [target_tm]⊢* (cfg_E (4 :: List.replicate (2 * (k + n)) 0 ++ a :: L) [])
e_even_pair_sweep
    (L R : List ℕ) (v0 v1 : ℕ) : (cfg_E L ((2 * v0) :: (2 * v1) :: R)) [target_tm]⊢⁺ (cfg_E ((2 * v1 + 2) :: List.replicate v0 0 ++ L) R)
e_two_zero_pair
    (L R : List ℕ) : (cfg_E L (2 :: 0 :: R)) [target_tm]⊢⁺ (cfg_E (2 :: 0 :: L) R)
e_even_single_to_D
    (L : List ℕ) (v0 : ℕ) : (cfg_E L [2 * v0]) [target_tm]⊢⁺ (cfg_D (0 :: List.replicate v0 0 ++ L) [])
c_odd_zeros_sweep
    (L R : List ℕ) (b r0 k : ℕ) : (cfg_C (List.replicate (2 * k + 1) 0 ++ (2 * b) :: L) (r0 :: R)) [target_tm]⊢⁺ (cfg_C L (List.replicate b 0 ++ (r0 + 4 * k + 4) :: R))
c_even_zeros_end
    (R : List ℕ) (r0 k : ℕ) : (cfg_C (List.replicate (2 * k) 0) (r0 :: R)) [target_tm]⊢⁺ (cfg_E [r0 + 4 * k + 2] R)
c_mid_stack_bounce
    (rest R : List ℕ) (a k d₁ : ℕ) : (cfg_C (List.replicate (2 * k) 0 ++ (a + 2) :: rest) (0 :: d₁ :: R)) [target_tm]⊢⁺ (cfg_E (a :: rest) ((4 * k + d₁ + 4) :: R))
two_round_to_D
    (L : List ℕ) (a k : ℕ) : (cfg_E (2 :: List.replicate (2 * k) 0 ++ (a + 2) :: L) []) [target_tm]⊢⁺ (cfg_D (0 :: List.replicate (2 * k + 3) 0 ++ a :: L) [])
mod4_zero_round_step
    (L : List ℕ) (a k p : ℕ) : (cfg_E ((4 * (p + 1)) :: List.replicate (2 * k) 0 ++ (a + 2) :: L) []) [target_tm]⊢⁺ (cfg_E (4 :: List.replicate p 2 ++ List.replicate (2 * (k + 1)) 0 ++ a :: L) [])
mod4_two_succ_round_to_D
    (L : List ℕ) (a k q : ℕ) : (cfg_E ((4 * (q + 1) + 2) :: List.replicate (2 * k) 0 ++ (a + 2) :: L) []) [target_tm]⊢⁺ (cfg_D (0 :: 0 :: List.replicate (q + 1) 2 ++ List.replicate (2 * (k + 1)) 0 ++ a :: L) [])
d_sweep_twos
    (R : List ℕ) (k j : ℕ) : (cfg_B (5 :: List.replicate k 4) (0 :: zeroTwoRun j R)) [target_tm]⊢⁺ (cfg_C [] (2 :: zeroTwoRun (j + k + 1) R))
e_sweep_zeroTwoRun
    (L R : List ℕ) (k : ℕ) : (cfg_E L (zeroTwoRun k R)) [target_tm]⊢* (cfg_E (List.replicate k 4 ++ L) R)
c_sweep_twos
    (R : List ℕ) (k : ℕ) : (cfg_C [] (2 :: zeroTwoRun k R)) [target_tm]⊢⁺ (cfg_E (List.replicate (k + 1) 4) R)
round_DC_self_heal_twos
    (R : List ℕ) (m d : ℕ) : (cfg_B (3 :: List.replicate (m + 1) 4) (d :: R)) [target_tm]⊢⁺ (cfg_E (List.replicate (m + 2) 4) ((d + 2) :: R))
c_sweep_zero_twos_growth
    (R : List ℕ) (k x d : ℕ) : (cfg_B ((2 * (x + 2) + 1) :: List.replicate (k + 1) 4) (d :: R)) [target_tm]⊢⁺ (cfg_E (List.replicate (k + 2) 4) (0 :: (List.replicate x 0 ++ ((d + 2) :: R))))
round_DC_stage1_zero_twos_to_six
    (R : List ℕ) (a k d : ℕ) : (cfg_B ((2 * (a + 1) + 1) :: 0 :: List.replicate (k + 1) 4) (d :: R)) [target_tm]⊢⁺ (cfg_E (6 :: List.replicate (k + 1) 4) (List.replicate a 0 ++ ((d + 2) :: R)))
round_DC_grow_twos_shield
    (R : List ℕ) (k d : ℕ) : (cfg_B (7 :: List.replicate (k + 1) 4) (d :: R)) [target_tm]⊢⁺ (cfg_E (2 :: List.replicate (k + 2) 4) ((d + 2) :: R))
c_peel_zero_even_pair
    (L R : List ℕ) (b r0 : ℕ) : (cfg_C (0 :: (2 * b) :: L) (r0 :: R)) [target_tm]⊢⁺ (cfg_C L (List.replicate b 0 ++ (r0 + 4) :: R))
e_sweep_safe_of_bottom_twos
    (m k : ℕ) : (cfg_E (2 :: List.replicate (2 * m) 0 ++ List.replicate (k + 1) 4) []) [target_tm]⊢⁺ (cfg_D (0 :: List.replicate (2 * m + 3) 0 ++ 2 :: List.replicate k 4) [])
e_sweep_preserve_bottom_twos
    (a m k : ℕ) : (cfg_E (2 :: List.replicate (2 * m) 0 ++ (a + 2) :: List.replicate (k + 1) 4) []) [target_tm]⊢⁺ (cfg_D (0 :: List.replicate (2 * m + 3) 0 ++ a :: List.replicate (k + 1) 4) [])
c_sweep_bottom_pos_safe
    (R : List ℕ) (a r0 : ℕ) : (∃ L' R', ((cfg_C [a + 1] (r0 :: R)) [target_tm]⊢⁺ (cfg_E L' R')) ∧ ValidStack675 .E L' R') ∧ (∃ m' L' R', ((cfg_C [0, a + 1] (r0 :: R)) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ ValidStack675 m' L' R' ∧ ¬(m' = .B ∧ L' = []))
c_peel_zeroEvenPairs_all
    {P : List ℕ} (hP : ZeroEvenPairs P) (L : List ℕ) {R : List ℕ} (hR : EvenNonEmptyList R) : ∃ R', EvenNonEmptyList R' ∧ ((cfg_C (P ++ L) (0 :: R)) [target_tm]⊢* (cfg_C L (0 :: R')))
e_drain_evenList_pair
    {R : List ℕ} (hR : EvenList R) : (∀ (a : ℕ) (L : List ℕ), ∃ L_out, L_out ≠ [] ∧ ((cfg_E (a :: L) R) [target_tm]⊢⁺ (cfg_B (L_out ++ L) [0]))) ∧ (∀ (L : List ℕ), ∃ L_out, L_out ≠ [] ∧ ((cfg_E L (0 :: R)) [target_tm]⊢⁺ (cfg_B (L_out ++ L) [0])))
c_barrier_bounce_and_drain
    (L_shield : List ℕ) (a : ℕ) {R : List ℕ} (hR : EvenNonEmptyList R) : ∃ L_prefix, L_prefix ≠ [] ∧ ((cfg_C ((a + 2) :: L_shield) (0 :: R)) [target_tm]⊢⁺ (cfg_B (L_prefix ++ a :: L_shield) [0]))
full_round_zeroEvenPairs_barrier_preserves_shield
    {P : List ℕ} (hP : ZeroEvenPairs P) (a k : ℕ) : (∃ L_prefix, L_prefix ≠ [] ∧ ((cfg_C (P ++ (a + 2) :: List.replicate (k + 1) 4) (0 :: zeroTwoRun (k + 1) [])) [target_tm]⊢⁺ (cfg_B (L_prefix ++ a :: List.replicate (k + 1) 4) [0]))) ∧ (∃ L_prefix, L_prefix ≠ [] ∧ ((cfg_E (2 :: (P ++ (a + 2) :: List.replicate (k + 1) 4)) []) [target_tm]⊢⁺ (cfg_B (L_prefix ++ a :: List.replicate (k + 1) 4) [0]))) ∧ ((cfg_E (2 :: List.replicate (2 * k) 0 ++ (a + 2) :: List.replicate (k + 1) 4) []) [target_tm]⊢⁺ (cfg_B (1 :: List.replicate (2 * k + 3) 0 ++ a :: List.replicate (k + 1) 4) [0]))
b_sweep_evenPosPrefix
    {P : List ℕ} (hP : EvenPosPrefix P) (L_tail R : List ℕ) : ∃ R_prefix, (cfg_B (bumpHead (P ++ L_tail)) (0 :: R)) [target_tm]⊢* (cfg_B (bumpHead L_tail) (0 :: (R_prefix ++ R)))
d_sweep_evenPosPrefix_all
    {P : List ℕ} (hP : EvenPosPrefix P) (R : List ℕ) (k : ℕ) : ∃ R_prefix, ((cfg_B (bumpHead (P ++ 4 :: List.replicate k 4)) (0 :: R)) [target_tm]⊢⁺ (cfg_C [] (2 :: zeroTwoRun (k + 1) (R_prefix ++ R)))) ∧ ((cfg_B (bumpHead (P ++ 4 :: List.replicate k 4)) (0 :: R)) [target_tm]⊢⁺ (cfg_E (List.replicate (k + 2) 4) (R_prefix ++ R)))
b_sweep_evenPosPrefix_evenList
    {P : List ℕ} (hP : EvenPosPrefix P) (L_tail R : List ℕ) : ∃ R_prefix, EvenList R_prefix ∧ ((cfg_B (bumpHead (P ++ L_tail)) (0 :: R)) [target_tm]⊢* (cfg_B (bumpHead L_tail) (0 :: (R_prefix ++ R))))
e_drain_evenNonEmptyList_shield
    (L_shield : List ℕ) {R : List ℕ} (hR : EvenNonEmptyList R) : ∃ L_prefix, L_prefix ≠ [] ∧ ((cfg_E L_shield R) [target_tm]⊢⁺ (cfg_B (L_prefix ++ L_shield) [0])) ∧ ValidStack675 .B (L_prefix ++ L_shield) [0]
full_round_DC_self_heal_and_drain
    {P : List ℕ} (hP : EvenPosPrefix P) (k : ℕ) : ∃ L_prefix, L_prefix ≠ [] ∧ ((cfg_B (bumpHead (P ++ 2 :: List.replicate (k + 1) 4)) [0]) [target_tm]⊢⁺ (cfg_B (L_prefix ++ List.replicate (k + 2) 4) [0])) ∧ ValidStack675 .B (L_prefix ++ List.replicate (k + 2) 4) [0]
full_round_DC_direct_growth_and_drain
    {P : List ℕ} (hP : EvenPosPrefix P) (k x : ℕ) : ∃ L_prefix, L_prefix ≠ [] ∧ ((cfg_B (bumpHead (P ++ (2 * (x + 2)) :: List.replicate (k + 1) 4)) [0]) [target_tm]⊢⁺ (cfg_B (L_prefix ++ List.replicate (k + 2) 4) [0])) ∧ ValidStack675 .B (L_prefix ++ List.replicate (k + 2) 4) [0]
multi_round_quadratic_barrier_shield_loop
    (a m n k : ℕ) : (((cfg_E (4 :: List.replicate (2 * m) 0 ++ (a + 2 * (n + 1)) :: List.replicate (k + 1) 4) []) [target_tm]⊢⁺ (cfg_E (4 :: List.replicate (2 * (m + n + 1)) 0 ++ a :: List.replicate (k + 1) 4) [])) ∧ ValidStack675 .E (4 :: List.replicate (2 * (m + n + 1)) 0 ++ a :: List.replicate (k + 1) 4) []) ∧ (((cfg_E (2 :: List.replicate (2 * m) 0 ++ List.replicate (k + 1) 4) []) [target_tm]⊢⁺ (cfg_B (1 :: List.replicate (2 * m + 3) 0 ++ 2 :: List.replicate k 4) [0])) ∧ ValidStack675 .B (1 :: List.replicate (2 * m + 3) 0 ++ 2 :: List.replicate k 4) [0])
c_zero_bottom_halts
    (R : List ℕ) : ((cfg_C [0] R) [target_tm]⊢⁺ (cfg_Halt_B_nil (bumpHead (bumpHead R)))) ∧ (step target_tm (cfg_Halt_B_nil (bumpHead (bumpHead R)))).isNone
b_even_zero_bottom_halts
    (k : ℕ) (R : List ℕ) : ((cfg_B [2 * k, 0] R) [target_tm]⊢⁺ (cfg_Halt_B_nil (bumpHead (bumpHead (List.replicate k 0 ++ bumpHead (bumpHead R)))))) ∧ (step target_tm (cfg_Halt_B_nil (bumpHead (bumpHead (List.replicate k 0 ++ bumpHead (bumpHead R)))))).isNone ∧ ValidStack675 .B [2 * k, 0] R
counterexample_C_two_erodes_and_halts
    ((cfg_C [2] [01]) [target_tm]⊢⁺ (cfg_Halt_B_nil [8])) ∧ (step target_tm (cfg_Halt_B_nil [8])).isNone ∧ ValidStack675 .C [2] [01]
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z :: R)))
rule_D_nil_cons
    (R : List ℕ) (d : ℕ) : (cfg_D [] (d :: R)) [target_tm]⊢⁺ (cfg_E [d + 1] R)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 B> 0` | 2 | 1 of 1 cells wrong, 21,435,802 times | `rule_B_nil` |
| `0 0 1 C> 0` | 6 | 1 of 3 cells wrong, 21,358,780 times | `c_zero_bottom_halts` |
| `0 0 1 0 1 B> 0` | 8 | 1 of 5 cells wrong, 21,348,597 times | `b_even_zero_bottom_halts` |
| `0 0 1 0 1 1 1 B> 0` | 10 | 1 of 7 cells wrong, 63 times | `b_even_zero_bottom_halts` |
| `0 0 1 0 1 1 1 1 1 B> 0` | 12 | 1 of 9 cells wrong, 9,978 times | `b_even_zero_bottom_halts` |
| `0 0 1 1 1 C> 0 1 0 1 1 0` | 42 | 2 of 10 cells wrong, 65 times | `counterexample_C_two_erodes_and_halts` |
| `0 0 1 0 1 1 1 1 1 1 1 B> 0` | 14 | 1 of 11 cells wrong, 12 times; always the cell 11 to the left | `b_even_zero_bottom_halts` |
| `0 0 1 0 1 1 1 1 1 1 1 1 1 B> 0` | 16 | 1 of 13 cells wrong, 82 times; always the cell 13 to the left | `b_even_zero_bottom_halts` |

2 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Chaotic Ack-like Bell.
- Newer tracker: An XOR bulk, one-sided after about 1.24M steps.
- Tracker: simulated to: 3.8e14 steps

## Used here

- DeepMind's map ran here for 469,762,047 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^14.3 steps (trusted).
