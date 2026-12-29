# What others know about 1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, by BGGBacioiuC, pull request 167, merged into its BB6 branch): nonhalting. Files: `verify/BB6Pair.v`, `verify/BB6PairEngine.v`. The submitted version was compiled here; see `README.md`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_1LC1RE_HHH0LD_1LE1LD_0RA0LF_1LF0LB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RA_1LC1RE_HHH0LD_1LE1LD_0RA0LF_1LF0LB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^0.8 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB`,
> a 6-mode asymmetric `(1, 2)`-separator pair-stack (`dSym = 1, sSym = 0`) admitting
> constant-step closure on every mode.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_inv437
    ((init []) [target_tm]⊢⁺ evalStackCfg .EL0 [] [(0, 0), (0, 0)]) ∧ Inv437 .EL0 [] [(0, 0), (0, 0)]
fl0_peel_step
    (R : List (ℕ × ℕ)) : ((cfg_FL0 [] R) [target_tm]⊢⁺ cfg_FL0 [] (bumpHead R))
fl0_peel_all
    (R : List (ℕ × ℕ)) (k : ℕ) : ((cfg_FL0 [] R) [target_tm]⊢* cfg_FL0 [] (bumpHead^[k] R))
fl0_peel_all_step
    (R : List (ℕ × ℕ)) (k : ℕ) : ((cfg_FL0 [] R) [target_tm]⊢⁺ cfg_FL0 [] (bumpHead^[k] (bumpHead R)))
mode_AL0_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ m' L' R', (cfg_AL0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R'
mode_DL0_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ m' L' R', (cfg_DL0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R'
mode_E00_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ m' L' R', (cfg_E00 L R) [target_tm]⊢⁺ evalStackCfg m' L' R'
mode_A10_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ m' L' R', (cfg_A10 L R) [target_tm]⊢⁺ evalStackCfg m' L' R'
mode_FL0_nonhalting_of_succ
    (a b : ℕ) (L R : List (ℕ × ℕ)) : ∃ L', (cfg_FL0 ((a + 1, b) :: L) R) [target_tm]⊢⁺ cfg_E00 L' R
mode_EL0_nonhalting_of_zero
    (b : ℕ) (L R : List (ℕ × ℕ)) : ∃ L', (cfg_EL0 ((0, b) :: L) R) [target_tm]⊢⁺ cfg_FL0 L' ((0, 0) :: R)
mode_EL0_nonhalting_of_add_two
    (a b : ℕ) (L R : List (ℕ × ℕ)) : ∃ L', (cfg_EL0 ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_A10 L' R
al0_step
    (a b d c : ℕ) (L R : List (ℕ × ℕ)) : (cfg_AL0 ((a + 1, b) :: L) ((d + 1, c) :: R)) [target_tm]⊢⁺ cfg_AL0 ((a + 2, b) :: L) ((d, c) :: R)
al0_two_steps
    (a b d c : ℕ) (L R : List (ℕ × ℕ)) : (cfg_AL0 ((a + 1, b) :: L) ((d + 2, c) :: R)) [target_tm]⊢⁺ cfg_AL0 ((a + 3, b) :: L) ((d, c) :: R)
dl0_step
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_DL0 ((a + 1, b) :: L) R) [target_tm]⊢⁺ cfg_DL0 ((a, b) :: L) (bumpHead R)
dl0_two_steps
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_DL0 ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_DL0 ((a, b) :: L) (bumpHead (bumpHead R))
fl0_nil_step
    (R : List (ℕ × ℕ)) : (cfg_FL0 [] R) [target_tm]⊢⁺ cfg_FL0 [] (bumpHead R)
fl0_nil_two_steps
    (R : List (ℕ × ℕ)) : (cfg_FL0 [] R) [target_tm]⊢⁺ cfg_FL0 [] (bumpHead (bumpHead R))
mode_FL0_singleton_zero_halt
    (b2 : ℕ) (R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_FL0 [(0, b2)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_EL0_singleton_one_halt
    (b2 : ℕ) (R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_EL0 [(1, b2)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
preimage_EL0_two_zeros_halt
    (b1 b2 : ℕ) (R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_EL0 [(0, b1), (0, b2)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_inv437_FL0_singleton_zero_halts
    Inv437 .FL0 [(0, 0)] [] ∧ ∃ cfg', ((evalStackCfg .FL0 [(0, 0)] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_inv437_EL0_singleton_one_halts
    Inv437 .EL0 [(1, 0)] [] ∧ ∃ cfg', ((evalStackCfg .EL0 [(1, 0)] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
mode_AL0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AL0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_DL0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DL0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_EL0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_EL0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_E00_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_E00 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_FL0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_FL0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_A10_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_A10 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 F> 1` | 2 | 1 of 2 cells wrong, 596,005 times | `mode_FL0_singleton_zero_halt`, `counterexample_inv437_FL0_singleton_zero_halts` |
| `0 0 1 E> 1` | 3 | 1 of 3 cells wrong, 483,824 times | `mode_EL0_singleton_one_halt`, `counterexample_inv437_EL0_singleton_one_halts` |
| `0 0 1 0 E> 1` | 4 | 1 of 4 cells wrong, 112,184 times | `preimage_EL0_two_zeros_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Bouncer + Chaotic Edge.
- Newer tracker: A regular bouncer with an irregular edge that does not repeat.
- Tracker: simulated to: 1.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^18.0 steps (native).
