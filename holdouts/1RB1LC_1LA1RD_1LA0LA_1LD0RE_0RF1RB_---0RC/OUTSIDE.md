# What others know about 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_HHH0RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_HHH0RC.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^59.3 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC`,
> a 6-mode symmetric `(2, 2)`-separator pair-stack (`dSym = 1, sSym = 0`) with mod-2/mod-3
> sweeps.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_inv681
    ∃ m L R, ((init []) [target_tm]⊢⁺ evalStackCfg m L R) ∧ Inv681 m L R
init_reaches_validStack681
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack681 cfg₀
al_peel_step
    (L' : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a' b : ℕ) : ((cfg_AL ((a' + 1 + 1, b) :: L') R) [target_tm]⊢⁺ cfg_AL ((a', b) :: L') (pushZero R))
al_peel_all
    (L' : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a' b k : ℕ) : ((cfg_AL ((a' + 2 * k, b) :: L') R) [target_tm]⊢* cfg_AL ((a', b) :: L') (pushZero^[k] R))
al_peel_all_step
    (L' : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a' b k : ℕ) : ((cfg_AL ((a' + 2 * (k + 1), b) :: L') R) [target_tm]⊢⁺ cfg_AL ((a', b) :: L') (pushZero^[k] (pushZero R)))
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
mode_A0_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (h : Inv681 .A0 L R) : ∃ m' L' R', ((cfg_A0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv681 m' L' R'
mode_A1_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (h : Inv681 .A1 L R) : ∃ m' L' R', ((cfg_A1 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv681 m' L' R'
mode_B0_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (h : Inv681 .B0 L R) : ∃ m' L' R', ((cfg_B0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv681 m' L' R'
mode_C0_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (h : Inv681 .C0 L R) : ∃ m' L' R', ((cfg_C0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv681 m' L' R'
mode_AL_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (h : Inv681 .AL L R) : ∃ m' L' R', ((cfg_AL L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv681 m' L' R'
mode_BR_step_of_inv
    (L R : List (ℕ × ℕ)) (h : Inv681 .BR L R) : (∃ m' L' R', ((cfg_BR L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv681 m' L' R') ∨ (∃ b, b % 2 = 0 ∧ R = [(1, b)])
al_mod2_step
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_AL ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_AL ((a, b) :: L) ((0, 0) :: R)
al_mod2_two_steps
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_AL ((a + 4, b) :: L) R) [target_tm]⊢⁺ cfg_AL ((a, b) :: L) ((0, 0) :: (0, 0) :: R)
br_mod3_step
    (d b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_BR L ((d + 3, b) :: R)) [target_tm]⊢⁺ cfg_BR ((0, 0) :: bumpHead L) ((d, b) :: R)
br_mod3_two_steps
    (d b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_BR L ((d + 6, b) :: R)) [target_tm]⊢⁺ cfg_BR ((0, 0) :: (1, 0) :: bumpHead L) ((d, b) :: R)
c0_zero_sep0_step
    (L R : List (ℕ × ℕ)) : (cfg_C0 ((0, 0) :: L) R) [target_tm]⊢⁺ cfg_C0 L (bumpHead (bumpHead R))
c0_zero_sep0_two_steps
    (L R : List (ℕ × ℕ)) : (cfg_C0 ((0, 0) :: (0, 0) :: L) R) [target_tm]⊢⁺ cfg_C0 L (bumpHead (bumpHead (bumpHead (bumpHead R))))
mode_BR_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hinv : Inv681 .BR L R) (hsafe : SafeBR681 R) : ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧ ValidStack681 cfg'
validStack681_halt_BR_one_singleton
    (L : List (ℕ × ℕ)) : ValidStack681 (cfg_BR L [(1, 0)]) ∧ ∃ cfg', ((cfg_BR L [(1, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack681_halt_A0_one_singleton
    (L : List (ℕ × ℕ)) : ValidStack681 (cfg_A0 L [(1, 0)]) ∧ ∃ cfg', ((cfg_A0 L [(1, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack681_halt_AL_zero_sep1_nil
    (L' : List (ℕ × ℕ)) : ValidStack681 (cfg_AL ((0, 1) :: L') []) ∧ ∃ cfg', ((cfg_AL ((0, 1) :: L') []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack681_halt_B0_nil_zero_singleton
    ValidStack681 (cfg_B0 [] [(0, 0)]) ∧ ∃ cfg', ((cfg_B0 [] [(0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_A0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_A0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_A1_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_A1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_B0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_B0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_C0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_C0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_AL_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AL L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_BR_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
validStack681_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack681 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack681 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 1 1 0 0` | 3 | 1 of 3 cells wrong, 16,724,770 times | `validStack681_halt_BR_one_singleton` |
| `A> 0 1 1 0 0` | 4 | 1 of 4 cells wrong, 9,814,219 times | `validStack681_halt_A0_one_singleton` |
| `0 0 A> 1 0 0` | 6 | 1 of 4 cells wrong, 6,206,344 times | `validStack681_halt_AL_zero_sep1_nil` |
| `0 B> 0 1 0 0` | 5 | 2 of 4 cells wrong, 704,216 times | `validStack681_halt_B0_nil_zero_singleton` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Neighbour of a family proved to halt.
- Tracker: simulated to: 1.4e13 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^144,000 steps (native).
