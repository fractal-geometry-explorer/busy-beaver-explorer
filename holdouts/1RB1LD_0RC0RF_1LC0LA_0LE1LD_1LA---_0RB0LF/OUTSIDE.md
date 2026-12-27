# What others know about 1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LAHHH_0RB0LF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LAHHH_0RB0LF.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^7.4 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF`,
> a 2-mode (`B`, `C`) asymmetric `(4, 1)`-separator pair-stack (`dSym = 1, sSym = 0`)
> combining a `b % 4` left-separator shield with mod-3 inner countdown transitions.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 8 longer or further statements are only in the file.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_inv341
    ∃ m L R, ((init []) [target_tm]⊢⁺ evalStackCfg m L R) ∧ Inv341 m L R
init_reaches_validStack341
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack341 cfg₀
init_reaches_C_zero_zero
    ((init []) [target_tm]⊢⁺ cfg_C [(0, 0)] [(0, 0)])
b_shift_one
    (l r : tape) : (⟨some B, ⟨0, l, 1 >> r⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some B, ⟨0, 1 >> l, r⟩⟩
b_shift_right
    (k : ℕ) : ∀ (l r : tape), (⟨some B, ⟨0, l, ([1] ^ k) +> r⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢* ⟨some B, ⟨0, ([1] ^ k) +> l, r⟩⟩
d_walk_one
    (l r : tape) : ((1 >> l) <{{D}} r) [target_tm]⊢⁺ (l <{{D}} (1 >> r))
d_walk_left
    (k : ℕ) : ∀ (l r : tape), (((([1] ^ k) +> l) <{{D}} r) : Cfg (Fin 2) (Fin 6)) [target_tm]⊢* (l <{{D}} (([1] ^ k) +> r))
close_B
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_B L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
close_B1_pos
    (L_base : List (ℕ × ℕ)) (a : ℕ) (R_rest : List (ℕ × ℕ)) : ∃ cfg', ((⟨some B, ⟨1, encLeft L_base, 0 >> encRight ((a + 1, 0) :: R_rest)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
step_B1_k4_start
    (W U : tape) : (⟨some B, ⟨1, W, 0 >> 1 >> 0 >> 1 >> 1 >> U⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some B, ⟨0, 0 >> 0 >> 0 >> 0 >> 0 >> W, U⟩⟩
step_B1_k4_mid
    (X_L Z : tape) : (⟨some B, ⟨0, 1 >> 1 >> X_L, 0 >> Z⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ (X_L <{{D}} (1 >> 0 >> 1 >> 1 >> Z))
step_B1_k4_end
    (W V : tape) : ((0 >> 0 >> 0 >> 0 >> 0 >> W) <{{D}} V) [target_tm]⊢⁺ ⟨some B, ⟨1, 1 >> 0 >> 0 >> W, 0 >> V⟩⟩
close_B1
    (L_base : List (ℕ × ℕ)) (a_top : ℕ) (R_rest : List (ℕ × ℕ)) (hR : a_top = 0 → ValidRRest R_rest) : ∃ cfg', ((⟨some B, ⟨1, encLeft L_base, 0 >> encRight ((a_top, 0) :: R_rest)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
step_D_turnaround
    (W V : tape) : (⟨some D, ⟨0, 0 >> 0 >> W, V⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some B, ⟨1, 1 >> W, 0 >> V⟩⟩
step_D_k1_start
    (X2 Z : tape) : (⟨some D, ⟨0, 0 >> 1 >> X2, Z⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ (X2 <{{D}} (1 >> 1 >> 0 >> Z))
close_D
    (L' : List (ℕ × ℕ)) : ∀ (b : ℕ) (a_top : ℕ) (R_rest : List (ℕ × ℕ)), (a_top = 0 → ValidRRest R_rest) → ∃ cfg', ((⟨some D, ⟨0, (([0] ^ (b % 4)) +> encLeft L'), encRight ((a_top, 0) :: R_rest)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
step_C_succ_start
    (X Y : tape) : (⟨some C, ⟨0, 1 >> 1 >> X, Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ (X <{{D}} (1 >> 0 >> 1 >> Y))
close_C
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_C L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
mode_B_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ m' L' R', ((cfg_B L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ (NoNonBottomSepZero L → NoNonBottomSepZero L')
b_drain_step
    (L R : List (ℕ × ℕ)) (a b d bR : ℕ) : (cfg_B ((a, b) :: L) ((d + 1, bR) :: R)) [target_tm]⊢⁺ (cfg_B ((a + 1, b) :: L) ((d, bR) :: R))
b_drain_loop
    (L R : List (ℕ × ℕ)) (a b d bR k : ℕ) : (cfg_B ((a, b) :: L) ((d + k, bR) :: R)) [target_tm]⊢* (cfg_B ((a + k, b) :: L) ((d, bR) :: R))
b_drain_to_C_empty
    (L : List (ℕ × ℕ)) (a b d bR : ℕ) : (cfg_B ((a, b) :: L) [(d, bR)]) [target_tm]⊢⁺ (cfg_C ((a + d + 1, b) :: L) [(0, 0)])
close_B1_pos_safe
    (L_base : List (ℕ × ℕ)) (a : ℕ) (R_rest : List (ℕ × ℕ)) : ∃ m' L' R', ((⟨some B, ⟨1, encLeft L_base, 0 >> encRight ((a + 1, 0) :: R_rest)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ (NoNonBottomSepZero L_base → NoNonBottomSepZero L')
close_B1_safe
    (L_base : List (ℕ × ℕ)) (a_top : ℕ) (R_rest : List (ℕ × ℕ)) (hR : a_top = 0 → ValidRRest R_rest) : ∃ m' L' R_out, ((⟨some B, ⟨1, encLeft L_base, 0 >> encRight ((a_top, 0) :: R_rest)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ evalStackCfg m' L' R_out) ∧ (NoNonBottomSepZero L_base → NoNonBottomSepZero L')
close_D_safe_of_noNonBottomSepZero
    (L' : List (ℕ × ℕ)) : ∀ (b a_top : ℕ) (R_rest : List (ℕ × ℕ)), (a_top = 0 → ValidRRest R_rest) → (L' ≠ [] → b % 4 ≠ 0) → NoNonBottomSepZero L' → ∃ m' L_out R_out, ((⟨some D, ⟨0, (([0] ^ (b % 4)) +> encLeft L'), encRight ((a_top, 0) :: R_rest)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ evalStackCfg m' L_out R_out)
mode_C_nonhalting_of_noNonBottomSepZero
    (L R : List (ℕ × ℕ)) (hL : NoNonBottomSepZero L) : ∃ m' L' R', (cfg_C L R) [target_tm]⊢⁺ evalStackCfg m' L' R'
c_sep2_mod3_round_step
    (L R : List (ℕ × ℕ)) (a c b2 d bR : ℕ) : (cfg_C ((a + 4, 2) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺ (cfg_C ((a + 1, 2) :: (c + 1, b2) :: L) ((d + 2, bR) :: R))
c_sep2_mod3_round_loop
    (L R : List (ℕ × ℕ)) (a c b2 d bR n : ℕ) : (cfg_C ((a + 1 + 3 * n, 2) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢* (cfg_C ((a + 1, 2) :: (c + n, b2) :: L) ((d + 2 * n, bR) :: R))
safeStack341_steps_to_validStack341
    (cfg : Cfg (Fin 2) (Fin 6)) (h : SafeStack341 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ ValidStack341 cfg'
counterexample_safeStack341_escapes_and_halts
    SafeStack341 (cfg_C [(0, 1), (1, 1)] [(0, 0)]) ∧ ValidStack341 (cfg_C [(0, 1), (1, 1)] [(0, 0)]) ∧ ∃ cfg', ((cfg_C [(0, 1), (1, 1)] [(0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
c_sep2_succ_to_B1
    (L R : List (ℕ × ℕ)) (a c b2 d bR : ℕ) : (cfg_C ((a + 1, 2) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺ (⟨some B, ⟨1, encLeft ((c + 1, b2) :: L), 0 >> encRight ((a, 0) :: (d + 1, bR) :: R)⟩⟩ : Cfg (Fin 2) (Fin 6))
c_sep2_exit_two_step
    (L R : List (ℕ × ℕ)) (c b2 d bR : ℕ) : (cfg_C ((2, 2) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺ (cfg_C ((c + 1, b2) :: L) ((d + 5, bR) :: R))
c_sep2_mod3_two_full
    (L R : List (ℕ × ℕ)) (c b2 d bR n : ℕ) : (cfg_C ((3 * n + 2, 2) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺ (cfg_C ((c + n + 1, b2) :: L) ((d + 2 * n + 5, bR) :: R))
c_sep2_exit_three_step
    (L R : List (ℕ × ℕ)) (c b2 d bR : ℕ) : (cfg_C ((3, 2) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺ (cfg_C ((0, 2) :: (c + 1, b2) :: L) ((d + 2, bR) :: R))
c_sep2_mod3_three_full
    (L R : List (ℕ × ℕ)) (c b2 d bR n : ℕ) : (cfg_C ((3 * n + 3, 2) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺ (cfg_C ((0, 2) :: (c + n + 1, b2) :: L) ((d + 2 * n + 2, bR) :: R))
c_sep3_step_ge4
    (L R : List (ℕ × ℕ)) (a c b2 d bR : ℕ) : (cfg_C ((a + 4, 3) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺ (cfg_C ((a + 1, 2) :: (0, 0) :: (c, b2) :: L) ((d + 2, bR) :: R))
c_sep2_exit_one_zero_nil_step
    (L : List (ℕ × ℕ)) (c b2 bR : ℕ) : (cfg_C ((1, 2) :: (c, b2) :: L) [(0, bR)]) [target_tm]⊢⁺ (cfg_C ((c + 1, b2) :: L) [(5, 0)])
c_sep2_exit_one_one_nil_step
    (L : List (ℕ × ℕ)) (c b2 bR : ℕ) : (cfg_C ((1, 2) :: (c, b2) :: L) [(1, bR)]) [target_tm]⊢⁺ (cfg_C ((2, 3) :: (c + 1, b2) :: L) [(0, 0)])
c_sep2_exit_one_two_nil_step
    (L : List (ℕ × ℕ)) (c b2 bR : ℕ) : (cfg_C ((1, 2) :: (c, b2) :: L) [(2, bR)]) [target_tm]⊢⁺ (cfg_C ((0, 1) :: (c + 1, b2) :: L) [(5, 0)])
c_sep2_mod3_one_safe_full
    (L R : List (ℕ × ℕ)) (c b2 d bR n : ℕ) : ∃ m' L' R_out, ((cfg_C ((3 * n + 1, 2) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺ evalStackCfg m' L' R_out) ∧ (NoNonBottomSepZero ((c, b2) :: L) → NoNonBottomSepZero L')
c_sep3_mod3_two_full
    (L R : List (ℕ × ℕ)) (c b2 d bR n : ℕ) : (cfg_C ((3 * n + 5, 3) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺ (cfg_C ((n + 1, 0) :: (c, b2) :: L) ((d + 2 * n + 7, bR) :: R))
c_sep3_mod3_three_full
    (L R : List (ℕ × ℕ)) (c b2 d bR n : ℕ) : (cfg_C ((3 * n + 6, 3) :: (c, b2) :: L) ((d, bR) :: R)) [target_tm]⊢⁺ (cfg_C ((0, 2) :: (n + 1, 0) :: (c, b2) :: L) ((d + 2 * n + 4, bR) :: R))
c_sep0_zero_to_C_empty
    (L : List (ℕ × ℕ)) (c b2 d bR : ℕ) : (cfg_C ((0, 0) :: (c, b2) :: L) [(d, bR)]) [target_tm]⊢⁺ cfg_C ((c + d + 3, b2) :: L) [(0, 0)]
c_sep1_zero_to_C_empty
    (L : List (ℕ × ℕ)) (c b2 d bR : ℕ) : (cfg_C ((0, 1) :: (c, b2) :: L) [(d, bR)]) [target_tm]⊢⁺ cfg_C ((d + 2, 0) :: (c, b2) :: L) [(0, 0)]
c_sep2_zero_to_C_empty
    (L : List (ℕ × ℕ)) (c b2 d bR : ℕ) : (cfg_C ((0, 2) :: (c, b2) :: L) [(d, bR)]) [target_tm]⊢⁺ cfg_C ((d + 2, 1) :: (c, b2) :: L) [(0, 0)]
c_sep3_zero_to_C_empty
    (L : List (ℕ × ℕ)) (c b2 d bR : ℕ) : (cfg_C ((0, 3) :: (c, b2) :: L) [(d, bR)]) [target_tm]⊢⁺ cfg_C ((d + 2, 2) :: (c, b2) :: L) [(0, 0)]
c_sep2_mod3_three_to_sep1_empty
    (L : List (ℕ × ℕ)) (c b2 d bR n : ℕ) : (cfg_C ((3 * n + 3, 2) :: (c, b2) :: L) [(d, bR)]) [target_tm]⊢⁺ cfg_C ((d + 2 * n + 4, 1) :: (c + n + 1, b2) :: L) [(0, 0)]
c_sep3_mod3_three_to_sep1_empty
    (L : List (ℕ × ℕ)) (c b2 d bR n : ℕ) : (cfg_C ((3 * n + 6, 3) :: (c, b2) :: L) [(d, bR)]) [target_tm]⊢⁺ cfg_C ((d + 2 * n + 6, 1) :: (n + 1, 0) :: (c, b2) :: L) [(0, 0)]
c_sep3_zero_mod3_zero_to_C_empty
    (L : List (ℕ × ℕ)) (c b2 bR n : ℕ) : (cfg_C ((0, 3) :: (c, b2) :: L) [(3 * n, bR)]) [target_tm]⊢⁺ cfg_C ((c + n + 1, b2) :: L) [(2 * n + 5, 0)]
c_sep3_zero_mod3_one_to_sep1_empty
    (L : List (ℕ × ℕ)) (c b2 bR n : ℕ) : (cfg_C ((0, 3) :: (c, b2) :: L) [(3 * n + 1, bR)]) [target_tm]⊢⁺ cfg_C ((2 * n + 4, 1) :: (c + n + 1, b2) :: L) [(0, 0)]
c_sep3_zero_mod3_two_safe_empty
    (L : List (ℕ × ℕ)) (c b2 bR n : ℕ) : ∃ m' L' R_out, ((cfg_C ((0, 3) :: (c, b2) :: L) [(3 * n + 2, bR)]) [target_tm]⊢⁺ evalStackCfg m' L' R_out) ∧ (NoNonBottomSepZero ((c, b2) :: L) → NoNonBottomSepZero L')
close_B1_zero_cons
    (R' : List (ℕ × ℕ)) : ∀ (L_base : List (ℕ × ℕ)) (d bR : ℕ), ∃ cfg', ((⟨some B, ⟨1, encLeft L_base, 0 >> encRight ((0, 0) :: (d + 1, bR) :: R')⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
b_drain_to_C_cons
    (L R : List (ℕ × ℕ)) (a b d bR d2 bR2 : ℕ) : (cfg_B ((a, b) :: L) ((d, bR) :: (d2, bR2) :: R)) [target_tm]⊢⁺ (cfg_C ((a + d + 1, b) :: L) ((d2 + 1, bR2) :: R))
close_B1_zero_cons_safe
    (R' : List (ℕ × ℕ)) : ∀ (L_base : List (ℕ × ℕ)) (d bR : ℕ), ∃ m' L' R_out, ((⟨some B, ⟨1, encLeft L_base, 0 >> encRight ((0, 0) :: (d + 1, bR) :: R')⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ evalStackCfg m' L' R_out) ∧ (NoNonBottomSepZero L_base → NoNonBottomSepZero L')
validStack341_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack341 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack341 cfg' ∨ (step target_tm cfg').isNone)
counterexample_validStack341_C_one_s0_cons_halts
    (a2 b2 : ℕ) (L'' R : List (ℕ × ℕ)) : ValidStack341 (cfg_C ((1, 0) :: (a2, b2) :: L'') R) ∧ ∃ cfg', ((cfg_C ((1, 0) :: (a2, b2) :: L'') R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
c_sep2_exit_one_zero_cons_step
    (L R'' : List (ℕ × ℕ)) (c b2 bR d2 bR2 : ℕ) : (cfg_C ((1, 2) :: (c, b2) :: L) ((0, bR) :: (d2, bR2) :: R'')) [target_tm]⊢⁺ (cfg_C ((c + 1, b2) :: L) ((d2 + 6, bR2) :: R''))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 0 1 1 C> 0` | 4 | 1 of 4 cells wrong, 119,941 times | `counterexample_validStack341_C_one_s0_cons_halts` |
| `1 0 0 1 C> 0 1 0` | 16 | 1 of 6 cells wrong, once; always the cell 4 to the left | `counterexample_safeStack341_escapes_and_halts` |

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "Event maps with a counter run-out": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 8613](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L8613): proved to halt together with `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0RC`

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 2.0e20 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^20.9 steps (trusted).
