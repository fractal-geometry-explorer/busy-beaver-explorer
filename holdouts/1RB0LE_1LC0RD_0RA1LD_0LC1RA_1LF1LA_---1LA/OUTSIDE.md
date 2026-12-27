# What others know about 1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_HHH1LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_HHH1LA.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^50,314 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA`,
> a 6-mode asymmetric `(1, 2)`-separator pair-stack (`dSym = 1, sSym = 0`) featuring
> inductive full left-stack peeling sweeps (`al_peel_all`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_inv161
    ((init []) [target_tm]⊢⁺ evalStackCfg .B0 [(0, 0)] []) ∧ Inv161 .B0 [(0, 0)] []
init_reaches_validStack161
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack161 cfg₀
al_peel_step
    (L' : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a' b : ℕ) : ((cfg_AL ((a' + 1 + 1, b) :: L') R) [target_tm]⊢⁺ cfg_AL ((a', b) :: L') (pushZero R))
al_peel_all
    (L' : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a' b k : ℕ) : ((cfg_AL ((a' + 2 * k, b) :: L') R) [target_tm]⊢* cfg_AL ((a', b) :: L') (pushZero^[k] R))
al_peel_all_step
    (L' : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) (a' b k : ℕ) : ((cfg_AL ((a' + 2 * (k + 1), b) :: L') R) [target_tm]⊢⁺ cfg_AL ((a', b) :: L') (pushZero^[k] (pushZero R)))
mode_A0_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hInv : Inv161 .A0 L R) : ∃ m' L' R', ((cfg_A0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv161 m' L' R'
mode_C1_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hInv : Inv161 .C1 L R) : ∃ m' L' R', ((cfg_C1 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv161 m' L' R'
mode_B0_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hInv : Inv161 .B0 L R) : ∃ m' L' R', ((cfg_B0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv161 m' L' R'
mode_D0_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hInv : Inv161 .D0 L R) : ∃ m' L' R', ((cfg_D0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv161 m' L' R'
mode_AL_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hInv : Inv161 .AL L R) : ∃ m' L' R', ((cfg_AL L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv161 m' L' R'
al_step_contraction
    (a b : ℕ) (L R : List (ℕ × ℕ)) : ((cfg_AL ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_AL ((a, b) :: L) ((0, 0) :: R))
al_two_steps
    (a b : ℕ) (L R : List (ℕ × ℕ)) : ((cfg_AL ((a + 4, b) :: L) R) [target_tm]⊢⁺ cfg_AL ((a, b) :: L) ((0, 0) :: (0, 0) :: R))
b0_al_two_steps
    (a b : ℕ) (L R : List (ℕ × ℕ)) : ((cfg_B0 ((a + 4, b) :: L) R) [target_tm]⊢⁺ cfg_AL ((a, b) :: L) ((0, 0) :: (0, 0) :: bumpHead R))
d0_zero_two_steps
    (b1 b2 : ℕ) (L R : List (ℕ × ℕ)) : ((cfg_D0 ((0, b1) :: (0, b2) :: L) R) [target_tm]⊢⁺ cfg_D0 L ((0, 0) :: (0, 0) :: R))
mode_B0_safe_avoids_E1
    (L R : List (ℕ × ℕ)) (hinv : Inv161 .B0 L R) (hsafe : SafeModeB0_161 L) : ∃ m' L' R', m' ≠ .E1 ∧ ((cfg_B0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv161 m' L' R'
turnaround_A0_nil_safe161
    (L : List (ℕ × ℕ)) (hinv : Inv161 .A0 L []) : ((cfg_A0 L []) [target_tm]⊢⁺ cfg_B0 (bumpHead L) []) ∧ ValidStack161 (cfg_B0 (bumpHead L) []) ∧ SafeModeB0_161 (bumpHead L)
validStack161_halt_E1_nil
    (R : List (ℕ × ℕ)) : ValidStack161 (cfg_E1 [] R) ∧ ∃ cfg', ((cfg_E1 [] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack161_halt_B0_nil
    (R : List (ℕ × ℕ)) : ValidStack161 (cfg_B0 [] R) ∧ ∃ cfg', ((cfg_B0 [] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack161_halt_AL_zero_singleton
    (R : List (ℕ × ℕ)) : ValidStack161 (cfg_AL [(0, 0)] R) ∧ ∃ cfg', ((cfg_AL [(0, 0)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack161_halt_E1_one_singleton
    (R : List (ℕ × ℕ)) : ValidStack161 (cfg_E1 [(1, 0)] R) ∧ ∃ cfg', ((cfg_E1 [(1, 0)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
mode_A0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_A0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_C1_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_C1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_B0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_B0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_D0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_D0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_E1_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_E1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_AL_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AL L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_E1_cons_nonhalting_of_inv
    (a b : ℕ) (L' R : List (ℕ × ℕ)) (hInv : Inv161 .E1 ((a, b) :: L') R) : ∃ m' L'' R', ((cfg_E1 ((a, b) :: L') R) [target_tm]⊢⁺ evalStackCfg m' L'' R') ∧ Inv161 m' L'' R'
validStack161_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack161 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack161 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 E> 0` | 1 | 1 of 1 cells wrong, 49,858,021 times | `validStack161_halt_E1_nil` |
| `0 0 A> 1` | 2 | 1 of 2 cells wrong, 49,913,026 times | `validStack161_halt_AL_zero_singleton` |
| `0 0 B> 0` | 4 | 1 of 2 cells wrong, 49,351 times; always the cell 1 to the left | `validStack161_halt_B0_nil` |
| `0 0 1 1 E> 0` | 4 | 1 of 4 cells wrong, 49,857,995 times | `validStack161_halt_E1_one_singleton` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m25](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m25) (9 files name this machine)

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: A 4/3 Bell where a second counter drains the main one.
- Tracker: simulated to: 1.2e79 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^16,768,000 steps (native).
