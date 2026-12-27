# What others know about 1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LF_1LC0RD_HHH1LA_0LA0RE_1LA1RA_1LB0LD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LF_1LC0RD_HHH1LA_0LA0RE_1LA1RA_1LB0LD.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^66,566 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD`,
> a 6-mode symmetric `(2, 2)`-separator pair-stack (`dSym = 1, sSym = 0`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ((init []) [target_tm]⊢⁺ evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack784
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack784 cfg₀
b0_peel_step
    (L' R : List (ℕ × ℕ)) (b : ℕ) (hb : b % 2 = 1) : ((cfg_B0 ((1, b) :: L') R) [target_tm]⊢⁺ cfg_B0 L' (bump4 R))
b0_peel_all
    (L' R : List (ℕ × ℕ)) (k : ℕ) : ((cfg_B0 (pushOne^[k] L') R) [target_tm]⊢* cfg_B0 L' (bump4^[k] R))
b0_peel_all_step
    (L' R : List (ℕ × ℕ)) (b : ℕ) (hb : b % 2 = 1) (k : ℕ) : ((cfg_B0 ((1, b) :: pushOne^[k] L') R) [target_tm]⊢⁺ cfg_B0 L' (bump4^[k] (bump4 R)))
mode_A0_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ m' L' R', (cfg_A0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R'
mode_FL_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ m' L' R', (cfg_FL L R) [target_tm]⊢⁺ evalStackCfg m' L' R'
br_one_s0_step
    (L R' : List (ℕ × ℕ)) : (cfg_BR L ((1, 0) :: R')) [target_tm]⊢⁺ cfg_BR ((0, 0) :: L) (bumpHead R')
a0_br_zero_s0_two_steps
    (L R' : List (ℕ × ℕ)) : (cfg_A0 L ((0, 0) :: R')) [target_tm]⊢⁺ cfg_B0 (bumpHead (bumpHead L)) R'
mode_BR_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hsafe : SafeBR784 L R) : ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧ ValidStack784 cfg'
mode_D1_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hsafe : SafeD1_784 L) : ∃ cfg', ((cfg_D1 L R) [target_tm]⊢⁺ cfg') ∧ ValidStack784 cfg'
turnaround_FL_nil
    (R : List (ℕ × ℕ)) : (cfg_FL [] R) [target_tm]⊢⁺ cfg_B0 [] (bumpHead R)
mode_B0_nil_L_halts
    (R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_B0 [] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_B1_nil_L_halts
    (R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_B1 [] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_D1_zero_s0_zero_halts
    (L2 R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_D1 ((0, 0) :: (0, 0) :: L2) R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack_FL_nil_halts
    ValidStack784 (cfg_FL [] []) ∧ ∃ cfg', ((cfg_FL [] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, (evalStackCfg m (x :: z :: L) R) [target_tm]⊢⁺ (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, (evalStackCfg m L (x :: z :: R)) [target_tm]⊢⁺ (evalStackCfg m' (f L) (g z :: R)))
mode_A0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_A0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_B0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_B0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_B1_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_B1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_D1_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_D1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_FL_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_FL L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_BR_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_B0_cons_nonhalting
    (a b : ℕ) (L' R : List (ℕ × ℕ)) : ∃ m' L'' R', (cfg_B0 ((a, b) :: L') R) [target_tm]⊢⁺ evalStackCfg m' L'' R'
mode_B1_cons_nonhalting
    (a b : ℕ) (L' R : List (ℕ × ℕ)) : ∃ m' L'' R', (cfg_B1 ((a, b) :: L') R) [target_tm]⊢⁺ evalStackCfg m' L'' R'
mode_BR_cons_R_nonhalting
    (d b : ℕ) (L R' : List (ℕ × ℕ)) : ∃ m' L' R'', (cfg_BR L ((d, b) :: R')) [target_tm]⊢⁺ evalStackCfg m' L' R''
validStack784_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack784 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack784 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 B> 0` | 1 | 1 of 1 cells wrong, 29,991,989 times | `mode_B0_nil_L_halts`, `mode_B1_nil_L_halts` |
| `0 0 F> 0` | 2 | 1 of 2 cells wrong, 40,568 times | `counterexample_validStack_FL_nil_halts` |
| `0 1 0 1 D> 0 0` | 12 | 2 of 5 cells wrong, 29,951,349 times | `mode_D1_zero_s0_zero_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "A 4/3 round map reaches a halting tail": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m105](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m105) (8 files name this machine)

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: A 4/3 Bell where a second counter drains the main one.
- Tracker: simulated to: 2.4e79 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^67,075,000 steps (native).
- We have our own proved map: `lean/Reduction.lean` (state (n, tail word), halts when iff assumes the map never gets stuck).
