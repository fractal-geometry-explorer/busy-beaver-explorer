# What others know about 1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, by BGGBacioiuC, pull request 167, merged into its BB6 branch): nonhalting. Files: `verify/BB6Pair.v`, `verify/BB6PairEngine.v`. The submitted version was compiled here; see `README.md`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_0LC0RF_1LD1LC_1RE1LB_HHH0RA_1RF0RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RA_0LC0RF_1LD1LC_1RE1LB_HHH0RA_1RF0RD.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^0.8 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD`,
> a 6-mode asymmetric `(2, 1)`-separator pair-stack (`dSym = 1, sSym = 0`) using the shared
> bounded run-window evaluator in `BusyBeaver.RunWin`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_inv397
    ((init []) [target_tm]⊢⁺ evalStackCfg .BR0 [(0, 0)] []) ∧ Inv397 .BR0 [(0, 0)] []
ar0_peel_step
    (L3 R : List (ℕ × ℕ)) (a9 b2 : ℕ) : ((cfg_AR0 ((a9 + 1 + 1, b2) :: L3) R) [target_tm]⊢⁺ cfg_AR0 ((a9 + 1, b2) :: L3) (bumpHead R))
ar0_peel_all
    (L3 R : List (ℕ × ℕ)) (a9 b2 k : ℕ) : ((cfg_AR0 ((a9 + 1 + k, b2) :: L3) R) [target_tm]⊢* cfg_AR0 ((a9 + 1, b2) :: L3) (bumpHead^[k] R))
ar0_peel_all_step
    (L3 R : List (ℕ × ℕ)) (a9 b2 k : ℕ) : ((cfg_AR0 ((a9 + 1 + (k + 1), b2) :: L3) R) [target_tm]⊢⁺ cfg_AR0 ((a9 + 1, b2) :: L3) (bumpHead^[k] (bumpHead R)))
mode_AR0_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hInv : Inv397 .AR0 R L) : ∃ m' R' L', ((cfg_AR0 L R) [target_tm]⊢⁺ evalStackCfg m' R' L') ∧ Inv397 m' R' L'
mode_C10_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hInv : Inv397 .C10 R L) : ∃ m' R' L', ((cfg_C10 L R) [target_tm]⊢⁺ evalStackCfg m' R' L') ∧ Inv397 m' R' L'
mode_B00_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hInv : Inv397 .B00 R L) : ∃ m' R' L', ((cfg_B00 L R) [target_tm]⊢⁺ evalStackCfg m' R' L') ∧ Inv397 m' R' L'
ar0_ge1_step
    (a : ℕ) (L R : List (ℕ × ℕ)) : ((cfg_AR0 ((a + 1, 0) :: L) R) [target_tm]⊢⁺ cfg_AR0 ((a, 0) :: L) (bumpHead R))
ar0_two_steps
    (a : ℕ) (L R : List (ℕ × ℕ)) : ((cfg_AR0 ((a + 2, 0) :: L) R) [target_tm]⊢⁺ cfg_AR0 ((a, 0) :: L) (bumpHead (bumpHead R)))
fr0_nil_two_steps
    (R : List (ℕ × ℕ)) : ((cfg_FR0 [] R) [target_tm]⊢⁺ cfg_FR0 [] (bumpHead (bumpHead R)))
cr0_succ_two_steps
    (a b d bR : ℕ) (L R : List (ℕ × ℕ)) : ((cfg_CR0 ((a + 1, b) :: L) ((d + 2, bR) :: R)) [target_tm]⊢⁺ cfg_CR0 ((a + 1 + 1 + 1, b) :: L) ((d, bR) :: R))
mode_CR0_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hInv : Inv397 .CR0 R L) : ∃ m' R' L', ((cfg_CR0 L R) [target_tm]⊢⁺ evalStackCfg m' R' L') ∧ Inv397 m' R' L'
mode_FR0_nonhalting_of_succ
    (a b : ℕ) (L R : List (ℕ × ℕ)) : ∃ L', (cfg_FR0 ((a + 1, b) :: L) R) [target_tm]⊢⁺ cfg_B00 L' R
mode_BR0_nonhalting_of_zero
    (b : ℕ) (L R : List (ℕ × ℕ)) : ∃ L', (cfg_BR0 ((0, b) :: L) R) [target_tm]⊢⁺ cfg_FR0 L' ((0, 0) :: R)
mode_BR0_nonhalting_of_add_two
    (a b : ℕ) (L R : List (ℕ × ℕ)) : ∃ L', (cfg_BR0 ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_C10 L' R
mode_FR0_singleton_zero_halt
    (b2 : ℕ) (R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_FR0 [(0, b2)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_BR0_singleton_one_halt
    (b2 : ℕ) (R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR0 [(1, b2)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
preimage_BR0_two_zeros_halt
    (b1 b2 : ℕ) (R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR0 [(0, b1), (0, b2)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_inv397_FR0_singleton_zero_halts
    Inv397 .FR0 [] [(0, 0)] ∧ ∃ cfg', ((evalStackCfg .FR0 [] [(0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_inv397_BR0_singleton_one_halts
    Inv397 .BR0 [] [(1, 0)] ∧ ∃ cfg', ((evalStackCfg .BR0 [] [(1, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
mode_CR0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CR0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_AR0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AR0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_BR0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_B00_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_B00 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_FR0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_FR0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_C10_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_C10 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `F> 1 0 0` | 2 | 1 of 2 cells wrong, 595,985 times | `mode_FR0_singleton_zero_halt`, `counterexample_inv397_FR0_singleton_zero_halts` |
| `B> 1 1 0 0` | 3 | 1 of 3 cells wrong, 483,808 times | `mode_BR0_singleton_one_halt`, `counterexample_inv397_BR0_singleton_one_halts` |
| `B> 1 0 1 0 0` | 4 | 1 of 4 cells wrong, 112,177 times | `preimage_BR0_two_zeros_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Bouncer + Chaotic Edge.
- Newer tracker: A regular bouncer with an irregular edge that does not repeat.
- Tracker: simulated to: 1.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^18.0 steps (native).
