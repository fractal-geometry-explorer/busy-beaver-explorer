# What others know about 1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RC_1LC0RB_1RE1LD_0LB0LF_HHH0RA_1LB1LD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RC_1LC0RB_1RE1LD_0LB0LF_HHH0RA_1LB1LD.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter.
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD`.
>
> Five-mode bounded-digit (`d <= 3`) stack counter closed under token sweeps and peel loops
> (`tok_ER_ones_sweep`, `tok_CL_ones_sweep`, `tok_DL_peel2_loop`, `bl_peel_step`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 9 longer or further statements are only in the file.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack558
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack558 cfg₀
tok_ER_0
    (K : List ℕ) (L3 : List (ℕ × ℕ)) (R1 : List ℕ) : (tok_ER K L3 (0 :: R1)) [target_tm]⊢⁺ tok_BR (1 :: K) L3 R1
tok_ER_1
    (K : List ℕ) (L3 : List (ℕ × ℕ)) (R1 : List ℕ) : (tok_ER K L3 (1 :: R1)) [target_tm]⊢⁺ tok_ER (1 :: 0 :: K) L3 R1
tok_ER_add2
    (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) : (tok_ER K L3 ((a + 2) :: R1)) [target_tm]⊢⁺ tok_CL K L3 (0 :: a :: R1)
tok_BR_nil
    (K : List ℕ) (L3 : List (ℕ × ℕ)) : (tok_BR K L3 []) [target_tm]⊢⁺ tok_CL K L3 [0]
tok_BR_0
    (K : List ℕ) (L3 : List (ℕ × ℕ)) (R1 : List ℕ) : (tok_BR K L3 (0 :: R1)) [target_tm]⊢⁺ tok_CL (0 :: K) L3 (bumpHeadNat R1)
tok_BR_succ
    (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) : (tok_BR K L3 ((a + 1) :: R1)) [target_tm]⊢⁺ tok_BR (0 :: K) L3 (a :: R1)
tok_CL_succ
    (k0 : ℕ) (K1 : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) : (tok_CL ((k0 + 1) :: K1) L3 (a :: R1)) [target_tm]⊢⁺ tok_DL (k0 :: K1) L3 ((a + 1) :: R1)
tok_DL_add2
    (k : ℕ) (K1 : List ℕ) (L3 : List (ℕ × ℕ)) (b : ℕ) (R1 : List ℕ) : (tok_DL ((k + 2) :: K1) L3 (b :: R1)) [target_tm]⊢⁺ tok_DL (k :: K1) L3 (0 :: b :: R1)
tok_DL_0_succ
    (m : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (b : ℕ) (R1 : List ℕ) : (tok_DL (0 :: (m + 1) :: K2) L3 (b :: R1)) [target_tm]⊢⁺ tok_ER ((m + 1) :: K2) L3 ((b + 1) :: R1)
tok_CL_1_0
    (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) : (tok_CL (1 :: 0 :: K2) L3 (a :: R1)) [target_tm]⊢⁺ tok_CL K2 L3 (0 :: (a + 1) :: R1)
tok_CL_1_succ
    (m : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) : (tok_CL (1 :: (m + 1) :: K2) L3 (a :: R1)) [target_tm]⊢⁺ tok_ER ((m + 1) :: K2) L3 ((a + 2) :: R1)
tok_CL_2_0
    (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) : (tok_CL (2 :: 0 :: K2) L3 (a :: R1)) [target_tm]⊢⁺ tok_CL K2 L3 (1 :: (a + 1) :: R1)
tok_CL_2_succ
    (m : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) : (tok_CL (2 :: (m + 1) :: K2) L3 (a :: R1)) [target_tm]⊢⁺ tok_ER (1 :: m :: K2) L3 ((a + 2) :: R1)
tok_CL_0_single_zero
    (L3 : List (ℕ × ℕ)) (R1 : List ℕ) : (tok_CL [0] L3 (0 :: R1)) [target_tm]⊢⁺ cfg_BR_n_n ((0, 0) :: bumpHead L3) (R1.map (fun x => (x, 0)))
tok_CL_1_succ_cl
    (m : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) : (tok_CL (1 :: (m + 1) :: K2) L3 (a :: R1)) [target_tm]⊢⁺ tok_CL ((m + 1) :: K2) L3 (0 :: a :: R1)
tok_CL_2_succ_cl
    (m : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) : (tok_CL (2 :: (m + 1) :: K2) L3 (a :: R1)) [target_tm]⊢⁺ tok_CL (1 :: m :: K2) L3 (0 :: a :: R1)
tok_CL_3_succ_er
    (m : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) : (tok_CL (3 :: (m + 1) :: K2) L3 (a :: R1)) [target_tm]⊢⁺ tok_ER (1 :: 0 :: (m + 1) :: K2) L3 ((a + 1) :: R1)
tok_BR_drain
    (a : ℕ) : ∀ (K : List ℕ) (L3 : List (ℕ × ℕ)) (R1 : List ℕ), (tok_BR K L3 (a :: R1)) [target_tm]⊢⁺ tok_CL (pushZeros (a + 1) K) L3 (bumpHeadNat R1)
cfg_CB_00_n_step
    (L R3 : List (ℕ × ℕ)) : (cfg_CB_00_n L R3) [target_tm]⊢⁺ tok_ER [10] L (R3.map Prod.fst)
tok_ER_1_nil
    (K : List ℕ) (L3 : List (ℕ × ℕ)) : ∃ cfg_, ((tok_ER K L3 [1]) [target_tm]⊢⁺ cfg_) ∧ (step target_tm cfg_).isNone
tok_ER_single_zero
    (p : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) : (tok_ER ((p + 1) :: K2) L3 [0]) [target_tm]⊢⁺ tok_CL ((p + 1) :: K2) L3 [00]
tok_ER_0_1_to_er
    (q : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (R1p : List ℕ) : (tok_ER ((q + 1) :: K2) L3 (0 :: 1 :: R1p)) [target_tm]⊢⁺ tok_ER (1 :: 1 :: (q + 1) :: K2) L3 (bumpHeadNat R1p)
tok_ER_0_0_nil
    (p : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) : (tok_ER ((p + 1) :: K2) L3 [00]) [target_tm]⊢⁺ tok_CL (1 :: p :: K2) L3 [000]
tok_ER_0_1_nil
    (p : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) : (tok_ER ((p + 1) :: K2) L3 [01]) [target_tm]⊢⁺ tok_CL ((p + 1) :: K2) L3 [0000]
tok_ER_0_0_succ
    (p : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (d : ℕ) (R3 : List ℕ) : (tok_ER ((p + 1) :: K2) L3 (0 :: 0 :: (d + 1) :: R3)) [target_tm]⊢⁺ tok_CL (1 :: p :: K2) L3 (0 :: 0 :: d :: R3)
tok_ER_0_1_succ
    (p : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (d : ℕ) (R3 : List ℕ) : (tok_ER ((p + 1) :: K2) L3 (0 :: 1 :: (d + 1) :: R3)) [target_tm]⊢⁺ tok_CL ((p + 1) :: K2) L3 (0 :: 0 :: 0 :: d :: R3)
tok_ER_0_2_succ
    (p : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (d : ℕ) (R3 : List ℕ) : (tok_ER ((p + 1) :: K2) L3 (0 :: 2 :: (d + 1) :: R3)) [target_tm]⊢⁺ tok_CL ((p + 1) :: K2) L3 (0 :: 0 :: 1 :: d :: R3)
tok_ER_1_0_nil
    (p : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) : (tok_ER ((p + 1) :: K2) L3 [10]) [target_tm]⊢⁺ tok_CL ((p + 1) :: K2) L3 [010]
tok_ER_0_2_nil
    (p : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) : (tok_ER ((p + 1) :: K2) L3 [0, 2]) [target_tm]⊢⁺ tok_CL ((p + 1) :: K2) L3 [0010]
tok_ER_0_add3_succ
    (p : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (b d : ℕ) (R3 : List ℕ) : (tok_ER ((p + 1) :: K2) L3 (0 :: (b + 3) :: (d + 1) :: R3)) [target_tm]⊢⁺ tok_CL (pushZeros (b + 1) (1 :: (p + 1) :: K2)) L3 (0 :: 1 :: d :: R3)
cl001_step
    (n : ℕ) (ih_er : ∀ R : List ℕ, wList R < n → EROutcome R) (R_next : List ℕ) (h_lt : wList R_next < n) : (∀ q K2 L3, ∃ cfg_, ((tok_ER (1 :: 1 :: (q + 1) :: K2) L3 R_next) [target_tm]⊢* cfg_) ∧ (step target_tm cfg_).isNone) ∨ (∃ a_c b_c R_c, wList (a_c :: b_c :: R_c) ≤ wList R_next + 6 ∧ ∀ q K2 L3, (tok_ER (1 :: 1 :: (q + 1) :: K2) L3 R_next) [target_tm]⊢⁺ tok_CL ((q + 1) :: K2) L3 (0 :: a_c :: b_c :: R_c))
cl001_bump_step
    (n : ℕ) (ih_er : ∀ R : List ℕ, wList R < n → EROutcome R) (R_sub : List ℕ) (h_le_n : wList R_sub ≤ n) (a' b' : ℕ) (R2' : List ℕ) (ha' : a' ≤ 1) (hcases : (R_sub = [00] ∧ a' = 0 ∧ b' = 0 ∧ R2' = []) ∨ wList (a' :: b' :: R2') + 1 ≤ wList R_sub) : (∀ q K2 L3, ∃ cfg_, ((tok_ER (1 :: 1 :: (q + 1) :: K2) L3 ((a' + 1) :: b' :: R2')) [target_tm]⊢* cfg_) ∧ (step target_tm cfg_).isNone) ∨ (∃ a_c b_c R_c, wList (a_c :: b_c :: R_c) ≤ wList R_sub + 4 ∧ ∀ q K2 L3, (tok_ER (1 :: 1 :: (q + 1) :: K2) L3 ((a' + 1) :: b' :: R2')) [target_tm]⊢⁺ tok_CL ((q + 1) :: K2) L3 (0 :: a_c :: b_c :: R_c))
tok_CL_1_d_exit
    (d : ℕ) (L4 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) : ∃ cfg_, ((tok_CL [1, d] L4 (a :: R1)) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_
cl_zeros_exit
    (d : ℕ) (L4 : List (ℕ × ℕ)) (m : ℕ) : ∀ R_cur : List ℕ, R_cur ≠ [] → ∃ cfg_, ((tok_CL (pushZeros m [d + 1]) L4 R_cur) [target_tm]⊢* cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone)
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
tok_ER_ones_sweep
    (m : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) (R1 : List ℕ) : (tok_ER K L3 (List.replicate m 1 ++ R1)) [target_tm]⊢* tok_ER (pushOneZero m K) L3 R1
tok_CL_ones_sweep
    (m k : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R1 : List ℕ) : (tok_CL (List.replicate m 1 ++ ((k + 1) :: K2)) L3 (a :: R1)) [target_tm]⊢* tok_CL ((k + 1) :: K2) L3 (List.replicate m 0 ++ (a :: R1))
tok_DL_peel2_loop
    (m k : ℕ) (K1 : List ℕ) (L3 : List (ℕ × ℕ)) (b : ℕ) (R1 : List ℕ) : (tok_DL ((k + 2 * m) :: K1) L3 (b :: R1)) [target_tm]⊢* tok_DL (k :: K1) L3 (List.replicate m 0 ++ (b :: R1))
bl_peel_step
    (a bL r bR : ℕ) (L R : List (ℕ × ℕ)) : (cfg_BL_n_n ((a + 1, bL) :: L) ((r + 1, bR) :: R)) [target_tm]⊢⁺ cfg_BL_n_n ((0, 0) :: (a, 0) :: L) ((r, 0) :: R)
bl_one_peel_step
    (r : ℕ) (L R : List (ℕ × ℕ)) : (cfg_BL_n_n ((1, 0) :: L) ((r + 1, 0) :: R)) [target_tm]⊢⁺ cfg_BL_n_n ((0, 0) :: (0, 0) :: L) ((r, 0) :: R)
dl_peel2_step
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_DL_n_n ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_DL_n_n ((a, 0) :: L) ((0, 0) :: R)
dl_peel2_s0
    (a : ℕ) (L R : List (ℕ × ℕ)) : (cfg_DL_n_n ((a + 2, 0) :: L) R) [target_tm]⊢⁺ cfg_DL_n_n ((a, 0) :: L) ((0, 0) :: R)
dl_peel2_loop
    (m a : ℕ) (L R : List (ℕ × ℕ)) : (cfg_DL_n_n ((a + 2 * m, 0) :: L) R) [target_tm]⊢* cfg_DL_n_n ((a, 0) :: L) (List.replicate m (0, 0) ++ R)
mode_BR_n_n_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_
mode_DL_n_n_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_DL_n_n L R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_
mode_CL_n_n_safe_nonhalting
    (L R : List (ℕ × ℕ)) (h : CLSafe L R) : ∃ cfg_, ((cfg_CL_n_n L R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_
mode_BL_n_n_nil_left_nonhalting
    (R : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_BL_n_n [] R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_
mode_BL_n_n_nil_right_nonhalting
    (L : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_BL_n_n L []) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_
mode_BL_n_n_succ_left_nonhalting
    (a9 b2 : ℕ) (L3 R : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_BL_n_n ((a9 + 1, b2) :: L3) R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_
mode_BL_n_n_zero_singleton_nonhalting
    (b2 a5 b6 : ℕ) (R7 : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_BL_n_n [(0, b2)] ((a5, b6) :: R7)) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_
mode_AR_0_n_nil_nonhalting
    (L : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_AR_0_n L []) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_
mode_AR_0_n_succ_nonhalting
    (a5 b2 : ℕ) (L R3 : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_AR_0_n L ((a5 + 1, b2) :: R3)) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_
validStack558_halt_CL_nil_nil
    ValidStack558 (cfg_CL_n_n [] []) ∧ ∃ cfg_halt, ((cfg_CL_n_n [] []) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack558_halt_AR_0_n_zero_nil
    (L : List (ℕ × ℕ)) : ValidStack558 (cfg_AR_0_n L [(0, 0)]) ∧ ∃ cfg_halt, ((cfg_AR_0_n L [(0, 0)]) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack558_halt_AR_0_n_zero_one
    (L : List (ℕ × ℕ)) : ValidStack558 (cfg_AR_0_n L [(0, 0), (1, 0)]) ∧ ∃ cfg_halt, ((cfg_AR_0_n L [(0, 0), (1, 0)]) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack558_halt_BR_zero_zero
    (L : List (ℕ × ℕ)) : ValidStack558 (cfg_BR_n_n L [(0, 0), (0, 0)]) ∧ ∃ cfg_halt, ((cfg_BR_n_n L [(0, 0), (0, 0)]) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack558_halt_DL_one_zero_nil
    (L : List (ℕ × ℕ)) : ValidStack558 (cfg_DL_n_n ((1, 0) :: (0, 0) :: L) []) ∧ ∃ cfg_halt, ((cfg_DL_n_n ((1, 0) :: (0, 0) :: L) []) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
tok_CL_0_cons
    (k1 : ℕ) (K2 : List ℕ) (L3 : List (ℕ × ℕ)) (R : List ℕ) : (tok_CL (0 :: k1 :: K2) L3 R) [target_tm]⊢⁺ tok_ER ((k1 + 1) :: K2) L3 R
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `C> 0 0` | 1 | 1 of 1 cells wrong, 38,574,978 times | `validStack558_halt_CL_nil_nil` |
| `A> 1 0 0` | 2 | 1 of 2 cells wrong, 28,679,548 times | `validStack558_halt_AR_0_n_zero_nil` |
| `E> 1 1 0 0` | 3 | 1 of 3 cells wrong, 28,686,465 times | `tok_ER_1_nil` |
| `B> 1 0 1 0 0` | 6 | 1 of 4 cells wrong, 23,662,943 times | `validStack558_halt_BR_zero_zero` |
| `1 0 1 D> 1 0` | 9 | 1 of 4 cells wrong, 233,362 times; always the cell 1 to the right | `validStack558_halt_DL_one_zero_nil` |
| `A> 1 0 1 1 0 0` | 5 | 1 of 5 cells wrong, 5,023,522 times | `validStack558_halt_AR_0_n_zero_one` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_RegularPairs.v, line 346](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_RegularPairs.v#L346): `guarded:  c0 -[tm]->* (F,(l,1,r)) -> exists t,l=[0;1]*>t`

## Wiki and community tracker

- Tracker class: Spaghetti.
- Newer tracker: Chaotic, with no passive part. Variants that keep run lengths mod 12 do halt.
- Tracker: simulated to: 1.3e14 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^13.0 steps (trusted).
