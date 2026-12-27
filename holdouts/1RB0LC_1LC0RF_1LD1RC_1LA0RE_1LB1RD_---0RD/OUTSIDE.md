# What others know about 1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_HHH0RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_HHH0RD.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^1.6 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD`,
> a 5-mode asymmetric `(3, 1)`-separator pair-stack (`dSym = 1, sSym = 0`) with mod-3
> left-separator sweeps.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack776
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack776 cfg₀
dl_peel1_step
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_DL_n_10 ((a + 1, b) :: L) R) [target_tm]⊢⁺ cfg_DL_n_10 ((a, b) :: L) (bumpHead R)
dl_peel1_loop
    (k a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_DL_n_10 ((a + k, b) :: L) R) [target_tm]⊢* cfg_DL_n_10 ((a, b) :: L) (bumpHead^[k] R)
dl_peel1_all_step
    (a b : ℕ) (L R : List (ℕ × ℕ)) (k : ℕ) : (cfg_DL_n_10 ((a + k + 1, b) :: L) R) [target_tm]⊢⁺ cfg_DL_n_10 ((a, b) :: L) (bumpHead^[k + 1] R)
dr_peel2_step
    (d b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_DR_n_n L ((d + 2, b) :: R)) [target_tm]⊢⁺ cfg_DR_n_n ((0, 0) :: L) ((d, b) :: R)
dr_peel2_loop
    (k d b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_DR_n_n L ((d + 2 * k, b) :: R)) [target_tm]⊢* cfg_DR_n_n (List.replicate k (0, 0) ++ L) ((d, b) :: R)
c0_zero_sep1_step
    (L R : List (ℕ × ℕ)) : (cfg_C0_0_0 ((0, 1) :: L) R) [target_tm]⊢⁺ cfg_C0_0_0 L ((1, 0) :: R)
c0_zero_sep1_sweep
    (k : ℕ) (L R : List (ℕ × ℕ)) : (cfg_C0_0_0 (List.replicate k (0, 1) ++ L) R) [target_tm]⊢* cfg_C0_0_0 L (List.replicate k (1, 0) ++ R)
cr_peel1_step
    (d b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_CR_n_n L ((d + 1, b) :: R)) [target_tm]⊢⁺ cfg_CR_n_n (bumpHead L) ((d, b) :: R)
cr_peel1_loop
    (k d b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_CR_n_n L ((d + k, b) :: R)) [target_tm]⊢* cfg_CR_n_n (bumpHead^[k] L) ((d, b) :: R)
d0_zero_sep0_step
    (L R : List (ℕ × ℕ)) : (cfg_D0_00_n L ((0, 0) :: R)) [target_tm]⊢⁺ cfg_D0_00_n ((0, 0) :: L) R
d0_zero_sep0_sweep
    (k : ℕ) (L R : List (ℕ × ℕ)) : (cfg_D0_00_n L (List.replicate k (0, 0) ++ R)) [target_tm]⊢* cfg_D0_00_n (List.replicate k (0, 0) ++ L) R
mode_DL_n_10_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DL_n_10 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_C0_0_0_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_C0_0_0 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_CR_n_n_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CR_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_DR_n_n_nonempty_L_nonhalting
    (a2 b2 : ℕ) (L2 : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DR_n_n ((a2, b2) :: L2) []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_DR_n_n_nonempty_R_nonhalting
    (L : List (ℕ × ℕ)) (d1 b1 : ℕ) (R1 : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DR_n_n L ((d1, b1) :: R1)) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_D0_00_n_nonempty_R_nonhalting
    (L : List (ℕ × ℕ)) (d15 b15 : ℕ) (R15 : List (ℕ × ℕ)) : ∃ cfg', ((cfg_D0_00_n L ((d15, b15) :: R15)) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_DR_n_n_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hsafe : SafeDR776 L R) : ∃ cfg', ((cfg_DR_n_n L R) [target_tm]⊢⁺ cfg') ∧ ValidStack776 cfg'
mode_D0_00_n_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hsafe : SafeD0776 R) : ∃ cfg', ((cfg_D0_00_n L R) [target_tm]⊢⁺ cfg') ∧ ValidStack776 cfg'
turnaround_CR_nil_nil
    (cfg_CR_n_n [] []) [target_tm]⊢⁺ cfg_D0_00_n [(0, 0)] []
turnaround_DR_zero_sep0_nil
    (L : List (ℕ × ℕ)) : (cfg_DR_n_n ((0, 0) :: L) []) [target_tm]⊢⁺ cfg_DL_n_10 L [(0, 0)]
mode_DR_n_n_nil_nil_halts
    ∃ cfg', ((cfg_DR_n_n [] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_D0_00_n_nil_R_halts
    (L : List (ℕ × ℕ)) : ∃ cfg', ((cfg_D0_00_n L []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_D0_00_n_zero_run_halts
    (k : ℕ) (L : List (ℕ × ℕ)) : ∃ cfg', ((cfg_D0_00_n L (List.replicate k (0, 0))) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack_CR_nil_nil_halts
    ValidStack776 (cfg_CR_n_n [] []) ∧ ∃ cfg', ((cfg_CR_n_n [] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
mode_DR_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DR_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_DL_n_10_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DL_n_10 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_C0_0_0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_C0_0_0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_CR_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CR_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_D0_00_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_D0_00_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
validStack776_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack776 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack776 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 D> 0 0` | 3 | 1 of 2 cells wrong, 84,617 times | `mode_DR_n_n_nil_nil_halts`, `mode_D0_00_n_nil_R_halts` and others |
| `0 0 C> 0 0 0` | 8 | 1 of 4 cells wrong, 39,482 times; always the cell 2 to the right | `counterexample_validStack_CR_nil_nil_halts` |
| `0 D> 0 1 0 0` | 7 | 1 of 4 cells wrong, 58,083 times | `mode_D0_00_n_zero_run_halts` |
| `0 D> 0 1 0 1 0 0` | 11 | 1 of 6 cells wrong, 12,948 times; always the cell 4 to the right | `mode_D0_00_n_zero_run_halts` |
| `0 D> 0 1 0 1 0 1 0 0` | 15 | 2 of 8 cells wrong, 8,442 times | `mode_D0_00_n_zero_run_halts` |
| `0 D> 0 1 0 1 0 1 0 1 0 0` | 19 | 2 of 10 cells wrong, 3 times | `mode_D0_00_n_zero_run_halts` |
| `0 D> 0 1 0 1 0 1 0 1 0 1 0 0` | 23 | 3 of 12 cells wrong, 3,736 times | `mode_D0_00_n_zero_run_halts` |
| `0 D> 0 1 0 1 0 1 0 1 0 1 0 1 0 0` | 27 | 3 of 14 cells wrong, once | `mode_D0_00_n_zero_run_halts` |

1 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Chaotic 1dCA-like in bouncer.
- Tracker: simulated to: 4.3e12 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^13.0 steps (trusted).
