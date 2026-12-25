# What others know about 1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_HHH0RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_HHH0RA.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^1.1 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA`.
>
> Symmetric `(2, 2)` bounded-digit (`d <= 7`) pair-stack counter closed under 2-step sweep
> contractions (`al_n_n_ge1_s0_step`, `al_n_n_ge2_s0_two_steps`, `cb_n_n_al_ge2_s0_two_steps`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_inv477
    ∃ m L R, ((init []) [target_tm]⊢⁺ evalStackCfg m L R) ∧ Inv477 m L R
init_reaches_validStack477
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack477 cfg₀
al_n_n_peel_step
    (L3 : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a : ℕ) : (cfg_AL_n_n ((a + 1, 0) :: L3) R) [target_tm]⊢⁺ (cfg_AL_n_n ((a, 0) :: L3) (bumpHead R))
al_n_n_peel_all
    (L3 : List (ℕ × ℕ)) (a : ℕ) (k : ℕ) (R : List (ℕ × ℕ)) : (cfg_AL_n_n ((a + k, 0) :: L3) R) [target_tm]⊢* (cfg_AL_n_n ((a, 0) :: L3) (bumpN k R))
al_n_n_peel_all_step
    (L3 : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a : ℕ) (k : ℕ) : (cfg_AL_n_n ((a + k + 1, 0) :: L3) R) [target_tm]⊢⁺ (cfg_AL_n_n ((a, 0) :: L3) (bumpN (k + 1) R))
mode_AL_n_n_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) : ∃ m' L' R', ((cfg_AL_n_n L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv477 m' L' R'
mode_CB_n_n_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) : ∃ m' L' R', ((cfg_CB_n_n L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv477 m' L' R'
mode_DR_n_n_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hInv : Inv477 .DR_n_n L R) : ∃ m' L' R', ((cfg_DR_n_n L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv477 m' L' R'
al_n_n_ge1_s0_step
    (a : ℕ) (L R : List (ℕ × ℕ)) : (cfg_AL_n_n ((a + 1, 0) :: L) R) [target_tm]⊢⁺ cfg_AL_n_n ((a, 0) :: L) (bumpHead R)
al_n_n_ge2_s0_two_steps
    (a : ℕ) (L R : List (ℕ × ℕ)) : (cfg_AL_n_n ((a + 2, 0) :: L) R) [target_tm]⊢⁺ cfg_AL_n_n ((a, 0) :: L) (bumpHead (bumpHead R))
cb_n_n_al_ge2_s0_two_steps
    (a : ℕ) (L R : List (ℕ × ℕ)) : (cfg_CB_n_n ((a + 2, 0) :: L) R) [target_tm]⊢⁺ cfg_AL_n_n ((a, 0) :: L) ((1, 0) :: R)
mode_BR_n_n_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hsafe : SafeBR477 R) : ∃ cfg', ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg') ∧ ValidStack477 cfg'
mode_CL_n_n_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hsafe : SafeCL477 L) : ∃ cfg', ((cfg_CL_n_n L R) [target_tm]⊢⁺ cfg') ∧ ValidStack477 cfg'
validStack477_halt_BR_zero_singleton_s0
    (L : List (ℕ × ℕ)) : ValidStack477 (cfg_BR_n_n L [(0, 0)]) ∧ ∃ cfg', ((cfg_BR_n_n L [(0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack477_halt_BR_zero_singleton_s1
    (L : List (ℕ × ℕ)) : ValidStack477 (cfg_BR_n_n L [(0, 1)]) ∧ ∃ cfg', ((cfg_BR_n_n L [(0, 1)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack477_halt_CL_zero_s0_nil
    (L3 : List (ℕ × ℕ)) : ValidStack477 (cfg_CL_n_n ((0, 0) :: L3) []) ∧ ∃ cfg', ((cfg_CL_n_n ((0, 0) :: L3) []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack477_halt_CL_to_BR_zero_singleton
    (L3 : List (ℕ × ℕ)) : ValidStack477 (cfg_CL_n_n ((0, 0) :: L3) [(0, 0), (0, 0)]) ∧ ∃ cfg', ((cfg_CL_n_n ((0, 0) :: L3) [(0, 0), (0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
mode_CL_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CL_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_DR_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DR_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_BR_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_AL_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AL_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_CB_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CB_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 C> 1 0` | 3 | 1 of 2 cells wrong, 16,517,882 times | `validStack477_halt_CL_zero_s0_nil` |
| `B> 1 0 0 0` | 3 | 1 of 3 cells wrong, 12,694,069 times | `validStack477_halt_BR_zero_singleton_s0`, `validStack477_halt_BR_zero_singleton_s1` |
| `0 C> 1 1 0 1 0 0 0` | 8 | 1 of 7 cells wrong, 12,090,686 times | `validStack477_halt_CL_to_BR_zero_singleton` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Spaghetti.
- Newer tracker: Tangled, chaotic tape. No structure that helps a proof yet.
- Tracker: simulated to: 1.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^11.8 steps (trusted).
