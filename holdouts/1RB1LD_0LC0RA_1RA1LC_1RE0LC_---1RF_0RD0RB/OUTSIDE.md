# What others know about 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LD_0LC0RA_1RA1LC_1RE0LC_HHH1RF_0RD0RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LD_0LC0RA_1RA1LC_1RE0LC_HHH1RF_0RD0RB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^10.0 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB`,
> a 6-mode asymmetric `(2, 1)`-separator two-sided pair-stack (`dSym = 1, sSym = 0`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_inv5
    ((init []) [target_tm]⊢⁺ evalStackCfg .BR [(0, 0)] []) ∧ Inv5 .BR [(0, 0)] []
init_reaches_validStack5
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack5 cfg₀
cl_peel_step
    (L' : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a b : ℕ) : ((cfg_CL ((a + 1, b) :: L') R) [target_tm]⊢⁺ cfg_CL ((a, b) :: L') (bumpHead R))
cl_peel_all
    (L' : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a b k : ℕ) : ((cfg_CL ((a + k, b) :: L') R) [target_tm]⊢* cfg_CL ((a, b) :: L') (bumpHead^[k] R))
cl_peel_all_step
    (L' : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a b k : ℕ) : ((cfg_CL ((a + k + 1, b) :: L') R) [target_tm]⊢⁺ cfg_CL ((a, b) :: L') (bumpHead^[k] (bumpHead R)))
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
mode_C0_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hInv : Inv5 .C0 L R) : ∃ m' L' R', ((cfg_C0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv5 m' L' R'
mode_AL_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hInv : Inv5 .AL L R) : ∃ m' L' R', ((cfg_AL L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv5 m' L' R'
mode_BR_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hInv : Inv5 .BR L R) : ∃ m' L' R', ((cfg_BR L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv5 m' L' R'
mode_CL_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hInv : Inv5 .CL L R) : ∃ m' L' R', ((cfg_CL L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv5 m' L' R'
cl_step_contraction
    (a b : ℕ) (L R : List (ℕ × ℕ)) : ((cfg_CL ((a + 1, b) :: L) R) [target_tm]⊢⁺ cfg_CL ((a, b) :: L) (bumpHead R))
cl_two_steps
    (a b : ℕ) (L R : List (ℕ × ℕ)) : ((cfg_CL ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_CL ((a, b) :: L) (bumpHead (bumpHead R)))
al_cl_two_steps
    (a b : ℕ) (L R : List (ℕ × ℕ)) : ((cfg_AL ((a + 4, b) :: L) R) [target_tm]⊢⁺ cfg_CL ((a, b) :: L) ((1, 0) :: bumpHead R))
br_zero_two_steps
    (L R : List (ℕ × ℕ)) : ((cfg_BR L ((0, 0) :: (0, 0) :: R)) [target_tm]⊢⁺ cfg_BR ((0, 0) :: (0, 0) :: L) R)
validStack5_halt_F0_nil
    (L : List (ℕ × ℕ)) : ValidStack5 (cfg_F0 L []) ∧ ∃ cfg_halt, ((cfg_F0 L []) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack5_halt_FR_nil
    (L : List (ℕ × ℕ)) : ValidStack5 (cfg_FR L []) ∧ ∃ cfg_halt, ((cfg_FR L []) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack5_halt_BR_one_nil
    (L : List (ℕ × ℕ)) : ValidStack5 (cfg_BR L [(1, 0)]) ∧ ∃ cfg_halt, ((cfg_BR L [(1, 0)]) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack5_halt_AL_zero_nil
    (L' : List (ℕ × ℕ)) : ValidStack5 (cfg_AL ((0, 0) :: L') []) ∧ ∃ cfg_halt, ((cfg_AL ((0, 0) :: L') []) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack5_halt_FR_two_nil
    (L : List (ℕ × ℕ)) : ValidStack5 (cfg_FR L [(2, 0)]) ∧ ∃ cfg_halt, ((cfg_FR L [(2, 0)]) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack5_halt_BR_zero_one_nil
    (L : List (ℕ × ℕ)) : ValidStack5 (cfg_BR L [(0, 0), (1, 0)]) ∧ ∃ cfg_halt, ((cfg_BR L [(0, 0), (1, 0)]) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
mode_C0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_C0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_F0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_F0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_FR_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_FR L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_AL_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AL L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_BR_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_CL_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CL L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_F0_cons_nonhalting_of_inv
    (d b : ℕ) (L R' : List (ℕ × ℕ)) (hInv : Inv5 .F0 L ((d, b) :: R')) : ∃ m' L' R'', ((cfg_F0 L ((d, b) :: R')) [target_tm]⊢⁺ evalStackCfg m' L' R'') ∧ Inv5 m' L' R''
mode_FR_cons_nonhalting_of_inv
    (d b : ℕ) (L R' : List (ℕ × ℕ)) (hInv : Inv5 .FR L ((d, b) :: R')) : ∃ m' L' R'', ((cfg_FR L ((d, b) :: R')) [target_tm]⊢⁺ evalStackCfg m' L' R'') ∧ Inv5 m' L' R''
validStack5_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack5 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack5 cfg' ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: A bouncer over a periodic texture, with defects.
- Tracker: simulated to: 1.1e14 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^10.6 steps (trusted).
