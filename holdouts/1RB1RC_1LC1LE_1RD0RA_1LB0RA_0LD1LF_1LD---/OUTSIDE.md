# What others know about 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LDHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LDHHH.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^146.7 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---`,
> a single-separator `(1, 1)` two-sided pair-stack (`dSym = 1, sSym = 0`) with stride-2
> and stride-4 token-drain contractions (`tok_ER0_add2_drain`, `tok_CL_11_drain`).
> Anchors the 4-machine E1 quad with `1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---`,
> `1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---`, and `1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 4 longer or further statements are only in the file.

```text
ar0_initial_sweep_head
    (L3 : List (ℕ × ℕ)) (R1 : List ℕ) (h0 : ∀ (K : List ℕ), (∃ cfg_, ((tok_AR0 K L3 (0 :: R1)) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_) ∨ (∃ K' a', ((tok_AR0 K L3 (0 :: R1)) [target_tm]⊢⁺ tok_BL K' L3 [a']) ∧ a' % 2 = 0)) (h1 : ∀ (K : List ℕ), (∃ cfg_, ((tok_AR0 K L3 (1 :: R1)) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_) ∨ (∃ K' a', ((tok_AR0 K L3 (1 :: R1)) [target_tm]⊢⁺ tok_BL K' L3 [a']) ∧ a' % 2 = 0)) (m : ℕ) : ∀ (K : List ℕ) (a : ℕ), a ≤ m → (∃ cfg_, ((tok_AR0 K L3 (a :: R1)) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_) ∨ (∃ K' a', ((tok_AR0 K L3 (a :: R1)) [target_tm]⊢⁺ tok_BL K' L3 [a']) ∧ a' % 2 = 0)
ar0_initial_sweep_len
    (L3 : List (ℕ × ℕ)) (n : ℕ) : ∀ (R : List ℕ), R.length ≤ n → ∀ (K : List ℕ), (∃ cfg_, ((tok_AR0 K L3 R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_) ∨ (∃ K' a', ((tok_AR0 K L3 R) [target_tm]⊢⁺ tok_BL K' L3 [a']) ∧ a' % 2 = 0)
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack83
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack83 cfg₀
tok_AR0_nil
    (K : List ℕ) (L3 : List (ℕ × ℕ)) : (tok_AR0 K L3 []) [target_tm]⊢⁺ tok_BL K L3 [4]
tok_AR0_0_nil
    (L3 : List (ℕ × ℕ)) : (tok_AR0 [] L3 [0]) [target_tm]⊢⁺ cfg_DL_n_n L3 [(3, 0)]
tok_AR0_0_zero
    (K : List ℕ) (L3 : List (ℕ × ℕ)) : (tok_AR0 (0 :: K) L3 [0]) [target_tm]⊢⁺ tok_BL K L3 [4]
tok_AR0_0_succ
    (k : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) : (tok_AR0 ((k + 1) :: K) L3 [0]) [target_tm]⊢⁺ tok_BL (1 :: 1 :: k :: K) L3 [4]
tok_AR0_00_nil
    (L3 : List (ℕ × ℕ)) : (tok_AR0 [] L3 [00]) [target_tm]⊢⁺ cfg_DL_n_n L3 [(7, 0)]
tok_AR0_00_zero
    (K : List ℕ) (L3 : List (ℕ × ℕ)) : (tok_AR0 (0 :: K) L3 [00]) [target_tm]⊢⁺ tok_BL K L3 [8]
tok_AR0_00_succ
    (k : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) : (tok_AR0 ((k + 1) :: K) L3 [00]) [target_tm]⊢⁺ tok_BL (1 :: 1 :: 1 :: 1 :: k :: K) L3 [4]
tok_AR0_00c
    (K : List ℕ) (L3 : List (ℕ × ℕ)) (c : ℕ) (R : List ℕ) : (tok_AR0 K L3 (0 :: 0 :: c :: R)) [target_tm]⊢⁺ tok_AR0 (1 :: K) L3 ((c + 2) :: R)
tok_AR0_0_succ_r
    (K : List ℕ) (L3 : List (ℕ × ℕ)) (b : ℕ) (R : List ℕ) : (tok_AR0 K L3 (0 :: (b + 1) :: R)) [target_tm]⊢⁺ tok_AR0 (2 :: K) L3 (b :: R)
tok_AR0_1_nil
    (K : List ℕ) (L3 : List (ℕ × ℕ)) : (tok_AR0 K L3 [1]) [target_tm]⊢⁺ tok_BL (1 :: K) L3 [4]
tok_AR0_add2
    (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) : (tok_AR0 K L3 ((a + 2) :: R)) [target_tm]⊢⁺ tok_AR0 (1 :: K) L3 (a :: R)
tok_BL_single_0
    (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) : (tok_BL [0] L3 (a :: R)) [target_tm]⊢⁺ cfg_CL_n_n L3 (((a + 1) :: R).map (fun x => (x, 0)))
tok_BL_double_0
    (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) : (tok_BL [00] L3 (a :: R)) [target_tm]⊢⁺ cfg_AR_0_n (bumpHead L3) ((a :: R).map (fun x => (x, 0)))
tok_BL_00k
    (k : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) : (tok_BL (0 :: 0 :: k :: K) L3 (a :: R)) [target_tm]⊢⁺ tok_AR0 ((k + 1) :: K) L3 (a :: R)
tok_BL_0_succ
    (k : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) : (tok_BL (0 :: (k + 1) :: K) L3 (a :: R)) [target_tm]⊢⁺ tok_AR0 (k :: K) L3 ((a + 1) :: R)
tok_BL_10
    (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) : (tok_BL (1 :: 0 :: K) L3 (a :: R)) [target_tm]⊢⁺ tok_BL K L3 (0 :: (a + 1) :: R)
tok_BL_11
    (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) : (tok_BL (1 :: 1 :: K) L3 (a :: R)) [target_tm]⊢⁺ tok_BL K L3 ((a + 4) :: R)
tok_BL_1_add2
    (k : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) : (tok_BL (1 :: (k + 2) :: K) L3 (a :: R)) [target_tm]⊢⁺ tok_AR0 (k :: K) L3 ((a + 3) :: R)
tok_BL_20
    (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) : (tok_BL (2 :: 0 :: K) L3 (a :: R)) [target_tm]⊢⁺ tok_BL K L3 ((a + 4) :: R)
tok_BL_2_succ
    (k : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) : (tok_BL (2 :: (k + 1) :: K) L3 (a :: R)) [target_tm]⊢⁺ tok_AR0 (k :: K) L3 ((a + 3) :: R)
tok_BL_add3_halts
    (k : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) (a : ℕ) (R : List ℕ) : ∃ cfg_, ((tok_BL ((k + 3) :: K) L3 (a :: R)) [target_tm]⊢⁺ cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone)
ar0_odd_sweep_le
    (L3 : List (ℕ × ℕ)) (R : List ℕ) (h1 : ∀ (K : List ℕ), ∃ K', ((tok_AR0 K L3 (1 :: R)) [target_tm]⊢⁺ tok_BL K' L3 [4]) ∧ W K' = W K + R.length ∧ ∃ ext, scores K' = scores K ++ ext) (n : ℕ) : ∀ (K : List ℕ) (a : ℕ), a ≤ n → a % 2 = 1 → ∃ K', ((tok_AR0 K L3 (a :: R)) [target_tm]⊢⁺ tok_BL K' L3 [4]) ∧ W K' = W K + R.length ∧ ∃ ext, scores K' = scores K ++ ext
ar0_odd_sweep
    (L3 : List (ℕ × ℕ)) (R : List ℕ) : ∀ (K : List ℕ) (a : ℕ), a % 2 = 1 → OddList R → ∃ K', ((tok_AR0 K L3 (a :: R)) [target_tm]⊢⁺ tok_BL K' L3 [4]) ∧ W K' = W K + R.length ∧ ∃ ext, scores K' = scores K ++ ext
ar0_even_sweep_le
    (L3 : List (ℕ × ℕ)) (R : List ℕ) (h0 : ∀ (k : ℕ) (K : List ℕ), ∃ K', ((tok_AR0 ((k + 1) :: K) L3 (0 :: R)) [target_tm]⊢⁺ tok_BL K' L3 [4]) ∧ (W K' < W ((k + 1) :: K) + R.length + 1 ∨ (W K' = W ((k + 1) :: K) + R.length + 1 ∧ ∃ ext, scores K' = scores ((k + 1) :: K) ++ ext))) (n : ℕ) : ∀ (k : ℕ) (K : List ℕ) (a : ℕ), a ≤ n → a % 2 = 0 → ∃ K', ((tok_AR0 ((k + 1) :: K) L3 (a :: R)) [target_tm]⊢⁺ tok_BL K' L3 [4]) ∧ (W K' < W ((k + 1) :: K) + R.length + 1 ∨ (W K' = W ((k + 1) :: K) + R.length + 1 ∧ ∃ ext, scores K' = scores ((k + 1) :: K) ++ ext))
ar0_even_sweep
    (L3 : List (ℕ × ℕ)) (R : List ℕ) : ∀ (k : ℕ) (K : List ℕ) (a : ℕ), a % 2 = 0 → OddList R → ∃ K', ((tok_AR0 ((k + 1) :: K) L3 (a :: R)) [target_tm]⊢⁺ tok_BL K' L3 [4]) ∧ (W K' < W ((k + 1) :: K) + R.length + 1 ∨ (W K' = W ((k + 1) :: K) + R.length + 1 ∧ ∃ ext, scores K' = scores ((k + 1) :: K) ++ ext))
bl_step_macro_len
    (L3 : List (ℕ × ℕ)) (n : ℕ) : ∀ (K : List ℕ), K.length ≤ n → ∀ (a : ℕ) (R : List ℕ), a % 2 = 0 → OddList R → (∃ cfg_, ((tok_BL K L3 (a :: R)) [target_tm]⊢* cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone)) ∨ (∃ K' a' R', ((tok_BL K L3 (a :: R)) [target_tm]⊢⁺ tok_BL K' L3 (a' :: R')) ∧ a' % 2 = 0 ∧ OddList R' ∧ W K' + R'.length < W K + R.length) ∨ (∃ K' P x y rest ext, ((tok_BL K L3 (a :: R)) [target_tm]⊢⁺ tok_BL K' L3 [4]) ∧ W K' = W K + R.length ∧ x < y ∧ scores K = P ++ (y :: rest) ∧ scores K' = P ++ (x :: ext))
bl_terminates_acc
    (L3 : List (ℕ × ℕ)) (m : ℕ) (ih_m : ∀ (K : List ℕ) (a : ℕ) (R : List ℕ), W K + R.length < m → a % 2 = 0 → OddList R → ∃ cfg_, ((tok_BL K L3 (a :: R)) [target_tm]⊢* cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone)) (S : List ℕ) (hacc : Acc (BoundedLex m) S) : ∀ (K : List ℕ) (a : ℕ) (R : List ℕ), scores K = S → W K + R.length = m → a % 2 = 0 → OddList R → ∃ cfg_, ((tok_BL K L3 (a :: R)) [target_tm]⊢* cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone)
bl_terminates_le
    (L3 : List (ℕ × ℕ)) (n : ℕ) : ∀ (m : ℕ), m ≤ n → ∀ (K : List ℕ) (a : ℕ) (R : List ℕ), W K + R.length = m → a % 2 = 0 → OddList R → ∃ cfg_, ((tok_BL K L3 (a :: R)) [target_tm]⊢* cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone)
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
stepStar_refl
    (c : Cfg (Fin 2) (Fin 6)) : c [target_tm]⊢* c
tok_AR0_add2_drain
    (k a : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) (R : List ℕ) : (tok_AR0 K L3 ((a + 2 * k) :: R)) [target_tm]⊢* tok_AR0 (List.replicate k 1 ++ K) L3 (a :: R)
tok_BL_11_drain
    (k a : ℕ) (K : List ℕ) (L3 : List (ℕ × ℕ)) (R : List ℕ) : (tok_BL (List.replicate (2 * k) 1 ++ K) L3 (a :: R)) [target_tm]⊢* tok_BL K L3 ((a + 4 * k) :: R)
ar_0_n_add2_step
    (L : List (ℕ × ℕ)) (a b : ℕ) (R : List (ℕ × ℕ)) : (cfg_AR_0_n L ((a + 2, b) :: R)) [target_tm]⊢⁺ cfg_AR_0_n ((0, 0) :: L) ((a, 0) :: R)
ar_0_n_add2_drain
    (k a : ℕ) (L R : List (ℕ × ℕ)) : (cfg_AR_0_n L ((a + 2 * k, 0) :: R)) [target_tm]⊢* cfg_AR_0_n (List.replicate k (0, 0) ++ L) ((a, 0) :: R)
mode_AR_0_n_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_AR_0_n L R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_
mode_BL_n_n_le_one_nonhalting
    (L R : List (ℕ × ℕ)) (hL : ∀ a b L', L ≠ (a + 2, b) :: L') : ∃ cfg_, ((cfg_BL_n_n L R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_
mode_BR_n_n_le_zero_or_nil_nonhalting
    (L R : List (ℕ × ℕ)) (hLR : R = [] ∨ ∀ a b L', L ≠ (a + 1, b) :: L') : ∃ cfg_, ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_
mode_CL_n_n_non_zero_nonhalting
    (L R : List (ℕ × ℕ)) (hL : ∀ b L', L ≠ (0, b) :: L') : ∃ cfg_, ((cfg_CL_n_n L R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_
mode_DL_n_n_non_zero_nonhalting
    (L R : List (ℕ × ℕ)) (hL : ∀ b L', L ≠ (0, b) :: L') : ∃ cfg_, ((cfg_DL_n_n L R) [target_tm]⊢⁺ cfg_) ∧ IsInStackSystem cfg_
mode_BL_n_n_allLeOne_validStack83
    (L R : List (ℕ × ℕ)) (h : AllLeOne L) : ∃ cfg_, ((cfg_BL_n_n L R) [target_tm]⊢⁺ cfg_) ∧ ValidStack83 cfg_
mode_BR_n_n_allZeroFirst_validStack83
    (L R : List (ℕ × ℕ)) (h : AllZeroFirst L) : ∃ cfg_, ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg_) ∧ ValidStack83 cfg_
mode_AR_0_n_validStack83
    (L R : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_AR_0_n L R) [target_tm]⊢⁺ cfg_) ∧ ValidStack83 cfg_
mode_CL_n_n_allPosFirst_validStack83
    (L R : List (ℕ × ℕ)) (h : AllPosFirst L) : ∃ cfg_, ((cfg_CL_n_n L R) [target_tm]⊢⁺ cfg_) ∧ ValidStack83 cfg_
mode_DL_n_n_allPosFirst_validStack83
    (L R : List (ℕ × ℕ)) (h : AllPosFirst L) : ∃ cfg_, ((cfg_DL_n_n L R) [target_tm]⊢⁺ cfg_) ∧ ValidStack83 cfg_
turnaround_AR_0_n_0_succ_pushes_two
    (L : List (ℕ × ℕ)) (b2 a10 b7 : ℕ) (R8 : List (ℕ × ℕ)) : (cfg_AR_0_n L ((0, b2) :: (a10 + 1, b7) :: R8)) [target_tm]⊢⁺ cfg_DL_n_n ((2, 0) :: L) ((a10, 0) :: R8)
mode_BL_n_n_ge2_halts
    (a15 b2 : ℕ) (L3 R : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_BL_n_n ((a15 + 2, b2) :: L3) R) [target_tm]⊢⁺ cfg_) ∧ (step target_tm cfg_).isNone
counterexample_validStack_BL_ge2_halts
    (a : ℕ) (L R : List (ℕ × ℕ)) : ValidStack83 (cfg_BL_n_n ((a + 2, 0) :: L) R) ∧ ∃ cfg_, ((cfg_BL_n_n ((a + 2, 0) :: L) R) [target_tm]⊢⁺ cfg_) ∧ (step target_tm cfg_).isNone
counterexample_validStack_BL_00_ge2_halts
    (a : ℕ) (L R : List (ℕ × ℕ)) : ValidStack83 (cfg_BL_n_n ((0, 0) :: (0, 0) :: (a + 2, 0) :: L) R) ∧ ∃ cfg', ((cfg_BL_n_n ((0, 0) :: (0, 0) :: (a + 2, 0) :: L) R) [target_tm]⊢⁺ cfg') ∧ ValidStack83 cfg' ∧ ∃ cfg_, (cfg' [target_tm]⊢⁺ cfg_) ∧ (step target_tm cfg_).isNone
tok_AR0_1_cons
    (K : List ℕ) (L3 : List (ℕ × ℕ)) (b : ℕ) (R : List ℕ) : (tok_AR0 K L3 (1 :: b :: R)) [target_tm]⊢⁺ tok_AR0 (0 :: K) L3 ((b + 2) :: R)
mode_AR_00_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_AR_00_n L R) [target_tm]⊢⁺ cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone)
mode_BL_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_BL_n_n L R) [target_tm]⊢⁺ cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone)
mode_BR_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone)
mode_AR_0_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_AR_0_n L R) [target_tm]⊢⁺ cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone)
mode_CL_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_CL_n_n L R) [target_tm]⊢⁺ cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone)
mode_DL_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg_, ((cfg_DL_n_n L R) [target_tm]⊢⁺ cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg_, (cfg [target_tm]⊢⁺ cfg_) ∧ (IsInStackSystem cfg_ ∨ (step target_tm cfg_).isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 1 B> 1` | 2 | 1 of 2 cells wrong, 49,972,761 times | `mode_BL_n_n_ge2_halts`, `mode_BR_n_n_ge1_cons_halts` and others |
| `1 1 1 0 1 0 B> 1` | 10 | 1 of 6 cells wrong, 24,955,774 times | `counterexample_validStack_BL_00_ge2_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 1.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^16.4 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^1757 visits of the right end without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
