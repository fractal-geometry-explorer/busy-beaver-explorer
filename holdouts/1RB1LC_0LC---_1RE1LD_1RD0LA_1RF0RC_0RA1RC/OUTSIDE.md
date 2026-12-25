# What others know about 1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LC_0LCHHH_1RE1LD_1RD0LA_1RF0RC_0RA1RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LC_0LCHHH_1RE1LD_1RD0LA_1RF0RC_0RA1RC.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^547.5 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC`,
> a symmetric `(2, 2)`-separator zero-digit pair-stack (`dSym = 0, sSym = 1`), sharing an
> E1 equivalence class with `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD` and the
> `TransducerReduction/` machine `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_step_2
    (W Z : tape) : (⟨some C, ⟨0, W, 0 >> Z⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ (W {{E}}> (1 >> 0 >> Z))
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack492
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack492 cfg₀
raw_base_five_zeros
    (W Z : tape) : (W {{E}}> (0 >> 0 >> 0 >> 0 >> 0 >> Z)) [target_tm]⊢⁺ ((1 >> W) {{E}}> (1 >> 1 >> 0 >> 0 >> Z))
raw_base_0_1
    (W Z : tape) : (W {{E}}> (0 >> 1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (1 >> 1 >> 0 >> 0 >> Z))
raw_base_1_1
    (W Z : tape) : (W {{E}}> (0 >> 0 >> 1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (1 >> 1 >> 0 >> 1 >> 0 >> Z))
raw_base_2_1
    (W Z : tape) : (W {{E}}> (0 >> 0 >> 0 >> 1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ ((1 >> 1 >> W) {{E}}> (1 >> 1 >> 0 >> 0 >> Z))
raw_halt_3
    (W Z : tape) : (W {{E}}> (0 >> 0 >> 0 >> 0 >> 1 >> Z)) [target_tm]⊢⁺ ((1 >> 0 >> 1 >> 1 >> W) {{D}}> (1 >> Z))
raw_step_0_0
    (W Z : tape) : (W {{E}}> (0 >> 1 >> Z)) [target_tm]⊢⁺ ((0 >> 1 >> W) {{E}}> Z)
raw_step_1_0
    (W Z : tape) : (W {{E}}> (0 >> 0 >> 1 >> Z)) [target_tm]⊢⁺ ((1 >> 1 >> 1 >> W) {{E}}> Z)
raw_step_2_0
    (W Z : tape) : (W {{E}}> (0 >> 0 >> 0 >> 1 >> Z)) [target_tm]⊢⁺ ((0 >> 1 >> 1 >> 1 >> W) {{E}}> Z)
raw_u01_Ret0_1
    (W Z : tape) : ((0 >> 1 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (1 >> 1 >> 0 >> 1 >> 0 >> Z))
raw_u01_Ret1_0
    (W Z : tape) : ((1 >> 0 >> 1 >> W) {{E}}> (1 >> 0 >> Z)) [target_tm]⊢⁺ ((1 >> W) {{E}}> (1 >> 0 >> 1 >> 0 >> Z))
raw_u01_Ret1_1
    (W Z : tape) : ((1 >> 0 >> 1 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ ((1 >> W) {{E}}> (1 >> 0 >> 1 >> 1 >> 0 >> Z))
raw_u01_Ret2_1
    (W Z : tape) : ((1 >> 1 >> 0 >> 1 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ ((1 >> W) {{E}}> (1 >> 1 >> 0 >> 1 >> 0 >> 0 >> Z))
raw_u111_Ret0_1
    (W Z : tape) : ((1 >> 1 >> 1 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (1 >> 1 >> 0 >> 1 >> 1 >> 0 >> Z))
raw_u111_Ret1_0
    (W Z : tape) : ((1 >> 1 >> 1 >> 1 >> W) {{E}}> (1 >> 0 >> Z)) [target_tm]⊢⁺ ((1 >> W) {{E}}> (1 >> 1 >> 0 >> 1 >> 0 >> Z))
raw_u111_Ret1_1
    (W Z : tape) : ((1 >> 1 >> 1 >> 1 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ ((1 >> W) {{E}}> (1 >> 1 >> 0 >> 1 >> 1 >> 0 >> Z))
raw_u111_Ret2_1
    (W Z : tape) : ((1 >> 1 >> 1 >> 1 >> 1 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ ((1 >> 1 >> W) {{E}}> (1 >> 1 >> 0 >> 1 >> 1 >> 0 >> Z))
raw_u11_Ret1_0
    (W Z : tape) : ((1 >> 1 >> 1 >> W) {{E}}> (1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (1 >> 1 >> 0 >> 1 >> 0 >> Z))
reachesRet_closes_ER
    (L : List (ℕ × ℕ)) {cfg : Cfg (Fin 2) (Fin 6)} (h : ReachesRet (encLeft L).tail cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
raw_d0_L00
    (W Z : tape) : ((0 >> 0 >> W) {{E}}> (1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (0 >> 1 >> 0 >> 0 >> Z))
raw_d0_b1_L00
    (W Z : tape) : ((0 >> 0 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (0 >> 1 >> 0 >> 1 >> 0 >> Z))
raw_d0_L01
    (W Z : tape) : ((0 >> 1 >> W) {{E}}> (1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (1 >> 1 >> 0 >> 0 >> Z))
raw_d0_b1_L01
    (W Z : tape) : ((0 >> 1 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (1 >> 1 >> 0 >> 1 >> 0 >> Z))
raw_d0_L10
    (W Z : tape) : ((1 >> 0 >> W) {{E}}> (1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (1 >> 0 >> 1 >> 0 >> Z))
raw_d0_b1_L10
    (W Z : tape) : ((1 >> 0 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (1 >> 0 >> 1 >> 1 >> 0 >> Z))
raw_d0_L110
    (W Z : tape) : ((1 >> 1 >> 0 >> W) {{E}}> (1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (0 >> 1 >> 0 >> 1 >> 0 >> Z))
raw_d0_b1_L110
    (W Z : tape) : ((1 >> 1 >> 0 >> W) {{E}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ (W {{E}}> (0 >> 1 >> 0 >> 1 >> 1 >> 0 >> Z))
close_d0
    (L : List (ℕ × ℕ)) (b : ℕ) (R₁ : List (ℕ × ℕ)) : ∃ cfg', ((cfg_ER L ((0, b) :: R₁)) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
er_d0_peel2_sep0_step
    (a bL : ℕ) (L₁ R₁ : List (ℕ × ℕ)) : (cfg_ER ((a + 2, bL) :: L₁) ((0, 0) :: R₁)) [target_tm]⊢⁺ cfg_ER ((a, bL) :: L₁) ((1, 0) :: incHead R₁)
er_d0_peel2_sep1_step
    (a bL : ℕ) (L₁ R₁ : List (ℕ × ℕ)) : (cfg_ER ((a + 2, bL) :: L₁) ((0, 1) :: R₁)) [target_tm]⊢⁺ cfg_ER ((a, bL) :: L₁) ((1, 0) :: (0, 0) :: R₁)
er_d0_zero_sep0_step
    (L₁ R₁ : List (ℕ × ℕ)) : (cfg_ER ((0, 0) :: L₁) ((0, 0) :: R₁)) [target_tm]⊢⁺ cfg_ER L₁ ((0, 0) :: (0, 0) :: R₁)
er_d0_zero_sep0_sweep
    (m : ℕ) : ∀ (L₁ R₁ : List (ℕ × ℕ)), (cfg_ER (List.replicate m (0, 0) ++ L₁) ((0, 0) :: R₁)) [target_tm]⊢* cfg_ER L₁ (List.replicate (m + 1) (0, 0) ++ R₁)
er_d0_zero_sep1_step
    (L₁ R₁ : List (ℕ × ℕ)) : (cfg_ER ((0, 0) :: L₁) ((0, 1) :: R₁)) [target_tm]⊢⁺ cfg_ER L₁ ((0, 0) :: (0, 1) :: R₁)
reachesRetSafe_closes_ER_nonhalting
    (L : List (ℕ × ℕ)) {cfg : Cfg (Fin 2) (Fin 6)} (h : ReachesRetSafe (encLeft L).tail cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
close_d0_nonhalting
    (L : List (ℕ × ℕ)) (b : ℕ) (R₁ : List (ℕ × ℕ)) : ∃ cfg', ((cfg_ER L ((0, b) :: R₁)) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_ER_nil_R_nonhalting
    (L : List (ℕ × ℕ)) : ∃ cfg', ((cfg_ER L []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_ER_ge5_R_nonhalting
    (L : List (ℕ × ℕ)) (d' b : ℕ) (R₁ : List (ℕ × ℕ)) : ∃ cfg', ((cfg_ER L ((d' + 5, b) :: R₁)) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_ER_noThree_tail_nonhalting
    (L : List (ℕ × ℕ)) (d₀ b : ℕ) (R₁ : List (ℕ × ℕ)) (hd₀ : d₀ ≠ 3) (hR₁ : NoThreeR R₁) : ∃ cfg', ((cfg_ER L ((d₀ + 1, b) :: R₁)) [target_tm]⊢⁺ cfg') ∧ ValidStack492 cfg'
mode_ER_sep1_le3_nonhalting
    (L : List (ℕ × ℕ)) (d₀ : ℕ) (R₁ : List (ℕ × ℕ)) (hd₀ : d₀ < 3) : ∃ cfg', ((cfg_ER L ((d₀ + 1, 1) :: R₁)) [target_tm]⊢⁺ cfg') ∧ ValidStack492 cfg'
mode_ER_four_halts
    (L : List (ℕ × ℕ)) (b : ℕ) (R₁ : List (ℕ × ℕ)) : ∃ cfg', ((cfg_ER L ((4, b) :: R₁)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack_ER_four_halts
    (R₁ : List (ℕ × ℕ)) (hR₁ : ∀ p ∈ R₁, p.2 < 2) : ValidStack492 (cfg_ER [] ((4, 0) :: R₁)) ∧ ∃ cfg', ((cfg_ER [] ((4, 0) :: R₁)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack_ER_00_30_halts
    (R₁ : List (ℕ × ℕ)) (hR₁ : ∀ p ∈ R₁, p.2 < 2) : ValidStack492 (cfg_ER [] ((0, 0) :: (2, 0) :: R₁)) ∧ ∃ cfg', ((cfg_ER [] ((0, 0) :: (2, 0) :: R₁)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
validStack492_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack492 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack492 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `C> 0 0 0 0 1` | 4 | 1 of 4 cells wrong, 49,970 times | `mode_ER_four_halts`, `counterexample_validStack_ER_four_halts` |
| `0 0 C> 1 0 0 0 1` | 10 | 1 of 6 cells wrong, 133 times | `counterexample_validStack_ER_00_30_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 1.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^130.7 steps (trusted).
- DeepMind states a deeper reach (10^547.5).
