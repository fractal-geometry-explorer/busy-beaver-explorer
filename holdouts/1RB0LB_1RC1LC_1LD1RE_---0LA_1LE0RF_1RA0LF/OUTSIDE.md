# What others know about 1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LB_1RC1LC_1LD1RE_HHH0LA_1LE0RF_1RA0LF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LB_1RC1LC_1LD1RE_HHH0LA_1LE0RF_1RA0LF.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^0.7 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF`.
>
> Five-mode bounded-digit `MItem` DFA stack counter (`cfg_D1_zero_sweep`, `step_DL_two_sweep`,
> `step_AB_ER_peel2_loop`) using base-3 valuation measures; twin of
> `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 9 longer or further statements are only in the file.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack519
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack519 cfg₀
step_entry_DL
    (b6 b2 : ℕ) (L7 R3 : List (ℕ × ℕ)) : (cfg_AR_n_n ((0, b6) :: L7) ((0, b2) :: R3)) [target_tm]⊢⁺ cfgDL R3 L7 [.run 1, .zero]
step_DL_zero
    (b : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) : (cfgDL R3 ((0, b) :: L) M) [target_tm]⊢⁺ cfgBB R3 (bumpHead L) M
step_DL_one
    (b : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) : (cfgDL R3 ((1, b) :: L) M) [target_tm]⊢⁺ cfgDL R3 (bumpHead L) (.run 0 :: M)
step_DL_two
    (b : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) : (cfgDL R3 ((2, b) :: L) M) [target_tm]⊢⁺ cfgDL R3 L (.run 1 :: .zero :: M)
step_DL_add3
    (a b : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) : (cfgDL R3 ((a + 3, b) :: L) M) [target_tm]⊢⁺ cfgAB R3 ((0, 0) :: (a, 0) :: L) M
step_AB_zero
    (R3 L : List (ℕ × ℕ)) (M : List MItem) : (cfgAB R3 L (.zero :: M)) [target_tm]⊢⁺ cfgBB R3 (bumpHead L) M
step_AB_run
    (d : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) : (cfgAB R3 L (.run d :: M)) [target_tm]⊢⁺ cfgER R3 (bumpHead L) (.run d :: M)
step_BB_zero_nil
    (R3 L : List (ℕ × ℕ)) : (cfgBB R3 L [.zero]) [target_tm]⊢⁺ cfg_CB_n_n (bumpHead L) R3
step_BB_zero_zero
    (R3 L : List (ℕ × ℕ)) (M : List MItem) : (cfgBB R3 L (.zero :: .zero :: M)) [target_tm]⊢⁺ cfgDL R3 (bumpHead L) (.run 0 :: M)
step_BB_zero_run
    (d : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) : (cfgBB R3 L (.zero :: .run d :: M)) [target_tm]⊢⁺ cfgDL R3 (bumpHead L) (.run (d + 1) :: M)
step_BB_run_zero_to_AB
    (R3 L : List (ℕ × ℕ)) (M : List MItem) : (cfgBB R3 L (.run 0 :: M)) [target_tm]⊢⁺ cfgAB R3 (bumpHead (bumpHead L)) M
step_BB_run_zero
    (R3 L : List (ℕ × ℕ)) (M : List MItem) (hM : ValidR0 M) : (cfgBB R3 L (.run 0 :: M)) [target_tm]⊢⁺ cfgER R3 (bumpHead (bumpHead (bumpHead L))) M
step_BB_run_succ
    (d : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) : (cfgBB R3 L (.run (d + 1) :: M)) [target_tm]⊢⁺ cfgER R3 (bumpHead (bumpHead L)) (.run d :: M)
step_ER_run_zero_nil
    (R3 L : List (ℕ × ℕ)) : (cfgER R3 L [.run 0]) [target_tm]⊢⁺ cfg_AR_n_n ((0, 0) :: L) R3
step_ER_run_zero_zero
    (R3 L : List (ℕ × ℕ)) (M : List MItem) : (cfgER R3 L (.run 0 :: .zero :: M)) [target_tm]⊢⁺ cfgAB R3 ((0, 0) :: L) M
step_ER_run_zero_run_zero
    (R3 L : List (ℕ × ℕ)) (M : List MItem) : (cfgER R3 L (.run 0 :: .run 0 :: M)) [target_tm]⊢⁺ cfgDL R3 L (.run 1 :: .zero :: M)
step_ER_run_zero_run_succ
    (d : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) : (cfgER R3 L (.run 0 :: .run (d + 1) :: M)) [target_tm]⊢⁺ cfgDL R3 L (.run 1 :: .run d :: M)
step_ER_run_one
    (R3 L : List (ℕ × ℕ)) (M : List MItem) : (cfgER R3 L (.run 1 :: M)) [target_tm]⊢⁺ cfgBB R3 (bumpHead (bumpHead L)) M
step_ER_run_add2
    (d : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) : (cfgER R3 L (.run (d + 2) :: M)) [target_tm]⊢⁺ cfgAB R3 (bumpHead L) (.run d :: M)
step_AB_zero_r0_run
    (c : ℕ) (R3 S : List (ℕ × ℕ)) (M : List MItem) (hM : ValidR0 M) : ValidR0 (gStep M) ∧ (gStep M).length = M.length + 1 ∧ val (gStep M) + 1 = 3 * val M ∧ StartsR1 (gStep M) ∧ (StartsR1 M → StartsR1R0 (gStep M)) ∧ ((cfgAB R3 ((0, 0) :: (c, 0) :: S) (.run 0 :: M)) [target_tm]⊢⁺ cfgDL R3 ((c + 1, 0) :: S) (.run 0 :: gStep M))
step_DL_add3_r0_run
    (c b : ℕ) (R3 S : List (ℕ × ℕ)) (M : List MItem) (hM : ValidR0 M) : ValidR0 (gStep M) ∧ (gStep M).length = M.length + 1 ∧ val (gStep M) + 1 = 3 * val M ∧ StartsR1 (gStep M) ∧ (StartsR1 M → StartsR1R0 (gStep M)) ∧ ((cfgDL R3 ((c + 3, b) :: S) (.run 0 :: M)) [target_tm]⊢⁺ cfgDL R3 ((c + 1, 0) :: S) (.run 0 :: gStep M))
step_DL_odd_r0_run
    (k : ℕ) : ∀ (b : ℕ) (R3 S : List (ℕ × ℕ)) (M : List MItem), ValidR0 M → ∃ M', ValidR0 M' ∧ M'.length = M.length + k + 1 ∧ val M' ≤ 1 + pow3 (k + 1) * val M ∧ StartsR0 M' ∧ ((StartsR1R0 M ∨ (StartsR1 M ∧ 1 ≤ k) ∨ 2 ≤ k) → StartsR0R1R0 M') ∧ ((cfgDL R3 ((2 * k + 1, b) :: S) (.run 0 :: M)) [target_tm]⊢⁺ cfgDL R3 (bumpHead S) (.run 0 :: M'))
step_DL_even_r0_run
    (k : ℕ) : ∀ (b : ℕ) (R3 S : List (ℕ × ℕ)) (M : List MItem), ValidR0 M → ∃ M', ValidR0 M' ∧ M'.length = M.length + k ∧ val M' ≤ pow3 k * val M ∧ ((cfgDL R3 ((2 * k + 2, b) :: S) (.run 0 :: M)) [target_tm]⊢⁺ cfgDL R3 S (.run 1 :: .zero :: .run 0 :: M'))
step_DL_zero_r1_z_r0
    (c' : ℕ) (R3 S : List (ℕ × ℕ)) (M : List MItem) (hM : ValidR0 M) : ((cfgDL R3 ((0, 0) :: (c', 0) :: S) (.run 1 :: .zero :: .run 0 :: M)) [target_tm]⊢⁺ cfgDL R3 ((c' + 4, 0) :: S) (.run 0 :: gStep M))
step_DL_Phi_raw
    (c'' : ℕ) (R3 S : List (ℕ × ℕ)) (M₁ : List MItem) (hV1 : ValidR0 M₁) : ValidR0 (Phi M₁) ∧ (Phi M₁).length = M₁.length + 4 ∧ val (Phi M₁) + 38 = 81 * val M₁ ∧ ((cfgDL R3 ((0, 0) :: (c'' + 1, 0) :: S) (.run 1 :: .zero :: .run 0 :: M₁)) [target_tm]⊢⁺ cfgDL R3 ((c'' + 1, 0) :: S) (Phi M₁))
helper_ShapeC
    {N : ℕ} (hIH : IHAt N) (R3 S' : List (ℕ × ℕ)) (M_t : List MItem) (hMt : validDFA true M_t) (hlt : M_t.length < N) : Closes (cfgAB R3 ((0, 0) :: S') (.run 1 :: .zero :: M_t)) ∨ ∃ M₁, ValidR0 M₁ ∧ M₁.length = M_t.length ∧ val M₁ ≤ val M_t ∧ ((cfgAB R3 ((0, 0) :: S') (.run 1 :: .zero :: M_t)) [target_tm]⊢⁺ cfgDL R3 S' (.run 1 :: .zero :: .run 0 :: M₁))
helper_ShapeB
    {N : ℕ} (hIH : IHAt N) (c'' : ℕ) (R3 S : List (ℕ × ℕ)) (M_t : List MItem) (hMt : validDFA true M_t) (hlt : M_t.length < N) : Closes (cfgAB R3 ((0, 0) :: (c'' + 1, 0) :: S) (.run 2 :: M_t)) ∨ ∃ out_M, ValidR0 out_M ∧ out_M.length = M_t.length + 3 ∧ val out_M < 27 * val M_t ∧ ((cfgAB R3 ((0, 0) :: (c'' + 1, 0) :: S) (.run 2 :: M_t)) [target_tm]⊢⁺ cfgDL R3 ((c'' + 1, 0) :: S) out_M)
step_AB_peel
    (R3 S : List (ℕ × ℕ)) (u1_t : List MItem) : (cfgAB R3 ((0, 0) :: S) (.run 1 :: .zero :: .run 1 :: .run 0 :: .run 0 :: u1_t)) [target_tm]⊢⁺ cfgAB R3 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: S) (.run 1 :: u1_t)
step_AB_Phi
    (R3 S : List (ℕ × ℕ)) (u : List MItem) (hu : ValidR0 u) : (cfgAB R3 ((0, 0) :: S) (gStep (Phi u))) [target_tm]⊢⁺ cfgAB R3 ((0, 0) :: (1, 0) :: (0, 0) :: (1, 0) :: S) (gStep u)
step_DL_Phi
    (R3 S : List (ℕ × ℕ)) (u' : List MItem) (hu' : ValidR0 u') : (cfgDL R3 (bumpHead ((1, 0) :: (0, 0) :: (1, 0) :: S)) (.run 0 :: u')) [target_tm]⊢⁺ cfgDL R3 (bumpHead S) (.run 0 :: Phi u')
wrap_PhiN_concrete
    (r : ℕ) (R3 S : List (ℕ × ℕ)) (w : List MItem) (hw : ValidR0 w) {P : List MItem → Prop} (hInner : Closes (cfgAB R3 ((0, 0) :: pushPhiStack r S) (gStep w)) ∨ ∃ u', ValidR0 u' ∧ P u' ∧ ((cfgAB R3 ((0, 0) :: pushPhiStack r S) (gStep w)) [target_tm]⊢⁺ cfgDL R3 (bumpHead (pushPhiStack r S)) (.run 0 :: u'))) : Closes (cfgAB R3 ((0, 0) :: S) (gStep (PhiN r w))) ∨ ∃ u', ValidR0 u' ∧ P u' ∧ ((cfgAB R3 ((0, 0) :: S) (gStep (PhiN r w))) [target_tm]⊢⁺ cfgDL R3 (bumpHead S) (.run 0 :: PhiN r u'))
step_AB_gStep_stage
    (R3 S' : List (ℕ × ℕ)) (w : List MItem) (hw : ValidR0 w) : Closes (cfgAB R3 ((0, 0) :: S') (gStep w)) ∨ (∃ wn, ValidR0 wn ∧ wn.length = w.length + 1 ∧ val wn < 3 * val w ∧ stage w < stage wn ∧ ((cfgAB R3 ((0, 0) :: S') (gStep w)) [target_tm]⊢⁺ cfgDL R3 (bumpHead S') (.run 0 :: wn))) ∨ (stage w = 3 ∧ ∃ M₁, ValidR0 M₁ ∧ M₁.length + 3 = w.length ∧ 27 * val M₁ + 16 ≤ val w ∧ ((cfgAB R3 ((0, 0) :: S') (gStep w)) [target_tm]⊢⁺ cfgDL R3 (bumpHead S') (.run 0 :: Phi M₁)))
step_DL_zero_r0_r0_to_AB
    (R3 : List (ℕ × ℕ)) (U : List MItem) (hU : ValidR0 U) : (cfgDL R3 [(0, 0)] (.run 0 :: .run 0 :: U)) [target_tm]⊢⁺ cfgAB R3 ((0, 0) :: [(0, 0)]) (gStep U)
step_AB_gStep_PhiN
    (r : ℕ) (R3 : List (ℕ × ℕ)) (w : List MItem) (hw : ValidR0 w) : Closes (cfgAB R3 ((0, 0) :: [(0, 0)]) (gStep (PhiN r w))) ∨ ∃ r' u, ValidR0 u ∧ (mLen u < mLen w ∨ (mLen u = mLen w ∧ mVal u < mVal w)) ∧ ((cfgAB R3 ((0, 0) :: [(0, 0)]) (gStep (PhiN r w))) [target_tm]⊢⁺ cfgDL R3 [(0, 0)] (.run 0 :: .run 0 :: PhiN r' u))
step_ER_even
    (m : ℕ) (R3 S₁ : List (ℕ × ℕ)) (M₂ : List MItem) (hM2 : validDFA false M₂) : Closes (cfgER R3 ((2 * m + 2, 0) :: S₁) M₂) ∨ ∃ out_M, ValidR0 out_M ∧ ((cfgER R3 ((2 * m + 2, 0) :: S₁) M₂) [target_tm]⊢⁺ cfgDL R3 S₁ out_M)
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
cfg_D1_zero_step
    (b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_D1 ((0, b) :: L) R) [target_tm]⊢⁺ cfg_D1 L ((0, 0) :: R)
cfg_D1_zero_s0
    (L R : List (ℕ × ℕ)) : (cfg_D1 ((0, 0) :: L) R) [target_tm]⊢⁺ cfg_D1 L ((0, 0) :: R)
cfg_D1_zero_sweep
    (m : ℕ) (L R : List (ℕ × ℕ)) : (cfg_D1 (List.replicate m (0, 0) ++ L) R) [target_tm]⊢* cfg_D1 L (List.replicate m (0, 0) ++ R)
cfg_D1_zero_sweep_nil
    (m : ℕ) (R : List (ℕ × ℕ)) : (cfg_D1 (List.replicate m (0, 0)) R) [target_tm]⊢⁺ cfg_BB_n_n [(0, 0)] (List.replicate m (0, 0) ++ R)
cfg_D1_zero_sweep_succ
    (m a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_D1 (List.replicate m (0, 0) ++ ((a + 1, b) :: L)) R) [target_tm]⊢⁺ cfg_AR_n_n ((a, 0) :: L) ((0, 0) :: (List.replicate m (0, 0) ++ R))
step_DL_two_sweep
    (m : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) : (cfgDL R3 (List.replicate m (2, 0) ++ L) M) [target_tm]⊢* cfgDL R3 L (pushRun1Zero m M)
step_AB_ER_peel2
    (d : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) : (cfgAB R3 L (.run (d + 2) :: M)) [target_tm]⊢⁺ cfgAB R3 (bumpHead (bumpHead L)) (.run d :: M)
step_AB_ER_peel2_loop
    (m d : ℕ) (R3 L : List (ℕ × ℕ)) (M : List MItem) : (cfgAB R3 L (.run (d + 2 * m) :: M)) [target_tm]⊢* cfgAB R3 (bumpIter (2 * m) L) (.run d :: M)
cfg_ER_nonempty_nonhalting
    (a b : ℕ) (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_ER_n_n ((a, b) :: L) R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
cfg_ER_bumpHead_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_ER_n_n (bumpHead L) R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AB_n_n_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AB_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_BB_n_n_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BB_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_BR_n_n_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
cfg_D1_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_D1 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_CB_n_n_nonempty_nonhalting
    (a1 b2 : ℕ) (L3 R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CB_n_n ((a1, b2) :: L3) R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AR_n_n_nil_right_nonhalting
    (L : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AR_n_n L []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AR_n_n_nil_left_nonhalting
    (R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AR_n_n [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AR_n_n_succ_left_nonhalting
    (a10 b6 : ℕ) (L7 R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AR_n_n ((a10 + 1, b6) :: L7) R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AR_n_n_succ_right_nonhalting
    (a11 b2 : ℕ) (L R3 : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AR_n_n L ((a11 + 1, b2) :: R3)) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
validStack519_halt_CB_nil
    (R : List (ℕ × ℕ)) : ValidStack519 (cfg_CB_n_n [] R) ∧ ∃ cfg_halt, ((cfg_CB_n_n [] R) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack519_halt_AR_zero_zero_nil
    (R3 : List (ℕ × ℕ)) : ValidStack519 (cfg_AR_n_n [(0, 0)] ((0, 0) :: R3)) ∧ ∃ cfg_halt, ((cfg_AR_n_n [(0, 0)] ((0, 0) :: R3)) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack519_halt_AR_two_sweep
    (m : ℕ) (R3 : List (ℕ × ℕ)) : ValidStack519 (cfg_AR_n_n ((0, 0) :: List.replicate m (2, 0)) ((0, 0) :: R3)) ∧ ∃ cfg_halt, ((cfg_AR_n_n ((0, 0) :: List.replicate m (2, 0)) ((0, 0) :: R3)) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 C> 0` | 1 | 1 of 1 cells wrong, 29,153,947 times | `validStack519_halt_CB_nil` |
| `0 0 B> 1` | 2 | 1 of 2 cells wrong, 18,151,469 times | `validStack519_halt_BR_nil_cons` |
| `0 0 1 A> 1` | 3 | 1 of 3 cells wrong, 18,157,072 times | `validStack519_halt_AR_zero_zero_nil`, `validStack519_halt_AR_two_sweep` |
| `0 0 1 1 1 0 1 A> 1` | 7 | 1 of 7 cells wrong, 2,306,818 times | `validStack519_halt_AR_two_sweep` |
| `0 0 1 1 1 0 1 1 1 0 1 A> 1` | 11 | 2 of 11 cells wrong, 79,038 times | `validStack519_halt_AR_two_sweep` |
| `0 0 1 1 1 0 1 1 1 0 1 1 1 0 1 A> 1` | 15 | 2 of 15 cells wrong, 18,904 times | `validStack519_halt_AR_two_sweep` |
| `0 0 1 1 1 0 1 1 1 0 1 1 1 0 1 1 1 0 1 A> 1` | 19 | 3 of 19 cells wrong, 14,495 times | `validStack519_halt_AR_two_sweep` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv.v, line 1558](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv.v#L1558): proved to halt together with `1RB0LB_1RC1LC_1LD1RE_---0LA_1LB0RF_1RA0LF`
- [verify/Eqv_v3.v, line 9081](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L9081): proved to halt together with `1RB0RF_1RC1LC_1LD1RA_---0LE_1RB0LB_1RE0LF`

## Wiki and community tracker

- Tracker class: Unknown.
- Tracker note: Simulated to 4.927e19 steps.
- Newer tracker: Looks like a structured block or counter machine. Not decoded.
- Tracker: simulated to: 1.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^18.5 steps (trusted).
