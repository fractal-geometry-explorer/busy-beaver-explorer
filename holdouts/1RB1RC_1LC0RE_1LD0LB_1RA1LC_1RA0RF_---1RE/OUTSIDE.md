# What others know about 1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_HHH1RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_HHH1RE.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^5.2 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE`,
> a 2-mode (`modeA`, `modeC`) asymmetric `(3, 1)`-separator pair-stack (`dSym = 1, sSym = 0`)
> with mod-3 separator contractions.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ((init []) [target_tm]⊢⁺ evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack260
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack260 cfg₀
walk_E_01
    (n : ℕ) (L_base R_rem : tape) : (⟨some E, ⟨0, L_base, ([11] ^ n) +> R_rem⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢* ⟨some E, ⟨0, push01 n L_base, R_rem⟩⟩
walk_C_01
    (n : ℕ) (L_base : tape) (R_cur : List (ℕ × ℕ)) : (⟨some C, ⟨1, push01 n L_base, encRight R_cur⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢* ⟨some C, ⟨1, L_base, encRight (pushZeroPairs n R_cur)⟩⟩
cfg_E0_peel2_step
    (d' b : ℕ) (L R' : List (ℕ × ℕ)) : (cfg_E0 L ((d' + 2, b) :: R')) [target_tm]⊢⁺ cfg_E0 ((0, 0) :: L) ((d', 0) :: R')
cfg_E0_peel2_loop
    (m : ℕ) : ∀ (d : ℕ) (L R' : List (ℕ × ℕ)), (cfg_E0 L ((d + 2 * m, 0) :: R')) [target_tm]⊢* cfg_E0 (List.replicate m (0, 0) ++ L) ((d, 0) :: R')
cfg_E_gt_peel2_step
    (d'' b : ℕ) (L R' : List (ℕ × ℕ)) : (cfg_E_gt L ((d'' + 2, b) :: R')) [target_tm]⊢⁺ cfg_E_gt ((0, 0) :: L) ((d'', 0) :: R')
cfg_E_gt_peel2_loop
    (m : ℕ) : ∀ (d : ℕ) (L R' : List (ℕ × ℕ)), (cfg_E_gt L ((d + 2 * m, 0) :: R')) [target_tm]⊢* cfg_E_gt (List.replicate m (0, 0) ++ L) ((d, 0) :: R')
cfg_C_id_zero_sep0_step
    (L' : List (ℕ × ℕ)) (k : ℕ) (R_tail : List (ℕ × ℕ)) : (cfg_C_id ((0, 0) :: L') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺ cfg_C_id L' ((2 * (k + 1), 0) :: R_tail)
cfg_C_id_zero_sep0_sweep
    (m : ℕ) : ∀ (k : ℕ) (L R_tail : List (ℕ × ℕ)), (cfg_C_id (List.replicate m (0, 0) ++ L) ((2 * k, 0) :: R_tail)) [target_tm]⊢* cfg_C_id L ((2 * (k + m), 0) :: R_tail)
cfg_C_lt_zero_sep0_step
    (L' R_rest : List (ℕ × ℕ)) : (cfg_C_lt ((0, 0) :: L') ((0, 0) :: R_rest)) [target_tm]⊢⁺ cfg_C_lt L' ((0, 0) :: (0, 0) :: R_rest)
cfg_C_lt_zero_sep0_sweep
    (m : ℕ) : ∀ (L R_rest : List (ℕ × ℕ)), (cfg_C_lt (List.replicate m (0, 0) ++ L) ((0, 0) :: R_rest)) [target_tm]⊢* cfg_C_lt L (List.replicate (m + 1) (0, 0) ++ R_rest)
cfg_E0_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_E0 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
cfg_C_id_nonhalting
    (L : List (ℕ × ℕ)) : ∀ (k : ℕ) (R_tail : List (ℕ × ℕ)), ∃ cfg', ((cfg_C_id L ((2 * k, 0) :: R_tail)) [target_tm]⊢* cfg') ∧ IsInStackSystem cfg'
cfg_C_lt_nonhalting
    (L : List (ℕ × ℕ)) : ∀ (R_rest : List (ℕ × ℕ)), ∃ cfg', ((cfg_C_lt L ((0, 0) :: R_rest)) [target_tm]⊢* cfg') ∧ IsInStackSystem cfg'
mode_C_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_C L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_A_nil_R_nonhalting
    (L : List (ℕ × ℕ)) : ∃ cfg', ((cfg_A L []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_A_zero_R_nonhalting
    (L : List (ℕ × ℕ)) (b : ℕ) (R' : List (ℕ × ℕ)) : ∃ cfg', ((cfg_A L ((0, b) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_A_two_R_nonhalting
    (L : List (ℕ × ℕ)) (b : ℕ) (R' : List (ℕ × ℕ)) : ∃ cfg', ((cfg_A L ((2, b) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_C_peel2_step
    (a' b : ℕ) (L' R : List (ℕ × ℕ)) : (cfg_C ((a' + 2, b) :: L') R) [target_tm]⊢⁺ cfg_C ((a', b) :: L') (bumpHead (bumpHead R))
turnaround_C_nil_L
    (R : List (ℕ × ℕ)) : (cfg_C [] R) [target_tm]⊢⁺ cfg_A [(0, 0), (0, 0)] (bumpHead (bumpHead R))
mode_A_four_R_nonhalting
    (L : List (ℕ × ℕ)) (b : ℕ) (R' : List (ℕ × ℕ)) : ∃ cfg', ((cfg_A L ((4, b) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_A_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hsafe : SafeA260 R) : ∃ cfg', ((cfg_A L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_A_one_R_halt
    (L : List (ℕ × ℕ)) (b : ℕ) (R' : List (ℕ × ℕ)) : ∃ cfg', ((cfg_A L ((1, b) :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_A_three_R_halt
    (L : List (ℕ × ℕ)) (b : ℕ) (R' : List (ℕ × ℕ)) : ∃ cfg', ((cfg_A L ((3, b) :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
preimage_C_nil_L_nil_R_halt
    ∃ cfg', ((cfg_C [] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack260_modeA_one_halts
    ValidStack260 (cfg_A [] [(1, 0)]) ∧ ∃ cfg', ((cfg_A [] [(1, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack260_modeC_nil_halts
    ValidStack260 (cfg_C [] []) ∧ ∃ cfg', ((cfg_C [] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, (evalStackCfg m (x :: z :: L) R) [target_tm]⊢⁺ (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, (evalStackCfg m L (x :: z :: R)) [target_tm]⊢⁺ (evalStackCfg m' (f L) (g z :: R)))
cfg_E0_cons
    (d : ℕ) : ∀ (b : ℕ) (L R' : List (ℕ × ℕ)), ∃ cfg', ((cfg_E0 L ((d, b) :: R')) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
cfg_E0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_E0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
cfg_E_gt_cons
    (d' : ℕ) : ∀ (b : ℕ) (L R' : List (ℕ × ℕ)), ∃ cfg', ((cfg_E_gt L ((d', b) :: R')) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
cid_2_s2_cons_closed
    (a1 b1 : ℕ) (L'' : List (ℕ × ℕ)) (k : ℕ) (R_tail : List (ℕ × ℕ)) : ∃ cfg', ((cfg_C_id ((2, 2) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
cfg_C_id_closed
    (L : List (ℕ × ℕ)) : ∀ (k : ℕ) (R_tail : List (ℕ × ℕ)), ∃ cfg', ((cfg_C_id L ((2 * k, 0) :: R_tail)) [target_tm]⊢* cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
cfg_C_lt_closed
    (L : List (ℕ × ℕ)) : ∀ (R_rest : List (ℕ × ℕ)), ∃ cfg', ((cfg_C_lt L ((0, 0) :: R_rest)) [target_tm]⊢* cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_A_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_A L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_C_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_C L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
cfg_E0_cons_nonhalting
    (d : ℕ) : ∀ (b : ℕ) (L R' : List (ℕ × ℕ)), ∃ cfg', ((cfg_E0 L ((d, b) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
cid_2_s2_cons_nonhalting
    (a1 b1 : ℕ) (L'' : List (ℕ × ℕ)) (k : ℕ) (R_tail : List (ℕ × ℕ)) : ∃ cfg', ((cfg_C_id ((2, 2) :: (a1, b1) :: L'') ((2 * k, 0) :: R_tail)) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
validStack260_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack260 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack260 cfg' ∨ (step target_tm cfg').isNone)
turnaround_A_nil_R_cons_L
    (a bL : ℕ) (L' : List (ℕ × ℕ)) : (cfg_A ((a, bL) :: L') []) [target_tm]⊢⁺ cfg_C ((a, bL) :: L') []
```

## Wiki and community tracker

- Tracker class: Shift-overflow bouncer counter.
- Newer tracker: Its nearest proved neighbours halt, so a halt here is possible.
- Tracker: simulated to: 1.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^18.9 steps (trusted).
