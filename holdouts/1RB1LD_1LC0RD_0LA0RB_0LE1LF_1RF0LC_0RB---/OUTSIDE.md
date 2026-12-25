# What others know about 1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RBHHH.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^1,068 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`,
> a 5-mode (`FB_n_n`, `CL_n_n`, `DB_n_n`, `DL_n_n`, `BR_0_n`) asymmetric `(1, 3)`-separator
> pair-stack (`dSym = 1, sSym = 0`). The nested `BR0` token loop is closed by nested strong
> induction on `(zTotal, countW1)` together with the well-founded prefix-decrement order
> `ChargeLt` on `chargesU` (`acc_chargeLt`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack62
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack62 cfg₀
db_exit_Z
    (L R : List (ℕ × ℕ)) : (cfg_DB_tok [.Z] L R) [target_tm]⊢⁺ (cfg_FB_n_n (bumpHead L) R)
db_step_Z_Z
    (U2 : List LTok) (L R : List (ℕ × ℕ)) : (cfg_DB_tok (.Z :: .Z :: U2) L R) [target_tm]⊢⁺ (cfg_BR0_tok (.D 0 :: U2) L R)
db_step_Z_Da
    (a : ℕ) (U2 : List LTok) (L R : List (ℕ × ℕ)) : (cfg_DB_tok (.Z :: .D a :: U2) L R) [target_tm]⊢⁺ (cfg_BR0_tok (.D (a + 1) :: U2) L R)
db_step_D0_Z
    (U2 : List LTok) (L R : List (ℕ × ℕ)) : (cfg_DB_tok (.D 0 :: .Z :: U2) L R) [target_tm]⊢⁺ (cfg_DB_tok U2 L ((0, 0) :: bumpHead R))
db_step_D0_D0
    (U2 : List LTok) (L R : List (ℕ × ℕ)) : (cfg_DB_tok (.D 0 :: .D 0 :: U2) L R) [target_tm]⊢⁺ (cfg_DB_tok U2 L ((0, 2) :: R))
db_step_D0_D1_nil
    (L R : List (ℕ × ℕ)) : (cfg_DB_tok [.D 0, .D 1] L R) [target_tm]⊢⁺ (cfg_FB_n_n (bumpHead L) ((0, 0) :: (0, 0) :: R))
db_step_D0_D1_Z
    (U3 : List LTok) (L R : List (ℕ × ℕ)) : (cfg_DB_tok (.D 0 :: .D 1 :: .Z :: U3) L R) [target_tm]⊢⁺ (cfg_BR0_tok (.D 0 :: U3) L ((0, 0) :: (0, 0) :: R))
db_step_D0_D1_Da
    (a : ℕ) (U3 : List LTok) (L R : List (ℕ × ℕ)) : (cfg_DB_tok (.D 0 :: .D 1 :: .D a :: U3) L R) [target_tm]⊢⁺ (cfg_BR0_tok (.D (a + 1) :: U3) L ((0, 0) :: (0, 0) :: R))
db_step_D0_Da2
    (a : ℕ) (U2 : List LTok) (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DB_tok (.D 0 :: .D (a + 2) :: U2) L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
db_step_D1
    (U1 : List LTok) (L R : List (ℕ × ℕ)) : (cfg_DB_tok (.D 1 :: U1) L R) [target_tm]⊢⁺ (cfg_BR0_tok (.D 0 :: .Z :: U1) L R)
db_step_D2
    (U1 : List LTok) (L R : List (ℕ × ℕ)) : (cfg_DB_tok (.D 2 :: U1) L R) [target_tm]⊢⁺ (cfg_DB_tok U1 L ((0, 0) :: (0, 0) :: R))
db_step_D3
    (U1 : List LTok) (L R : List (ℕ × ℕ)) : (cfg_DB_tok (.D 3 :: U1) L R) [target_tm]⊢⁺ (cfg_BR0_tok (.D 0 :: .D 0 :: .Z :: U1) L R)
db_step_Da4
    (a : ℕ) (U1 : List LTok) (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DB_tok (.D (a + 4) :: U1) L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
br0_step_R_succ
    (U : List LTok) (L : List (ℕ × ℕ)) (a b : ℕ) (R1 : List (ℕ × ℕ)) : (cfg_BR0_tok U L ((a + 1, b) :: R1)) [target_tm]⊢⁺ (cfg_BR0_tok (.Z :: U) L ((a, b) :: R1))
br0_step_R_0_0
    (U : List LTok) (L R1 : List (ℕ × ℕ)) : (cfg_BR0_tok U L ((0, 0) :: R1)) [target_tm]⊢⁺ (cfg_BR0_tok (.D 0 :: U) L R1)
br0_step_R_0_1
    (U : List LTok) (L R1 : List (ℕ × ℕ)) : (cfg_BR0_tok U L ((0, 1) :: R1)) [target_tm]⊢⁺ (cfg_DB_tok U L ((0, 0) :: bumpHead R1))
br0_step_R_0_2
    (U : List LTok) (L R1 : List (ℕ × ℕ)) : (cfg_BR0_tok U L ((0, 2) :: R1)) [target_tm]⊢⁺ (cfg_DB_tok U L ((0, 0) :: (0, 0) :: R1))
br0_step_nil_Z
    (U1 : List LTok) (L : List (ℕ × ℕ)) : (cfg_BR0_tok (.Z :: U1) L []) [target_tm]⊢⁺ (cfg_DB_tok (.Z :: U1) L [(0, 0), (0, 0)])
br0_step_nil_D0
    (U1 : List LTok) (L : List (ℕ × ℕ)) : (cfg_BR0_tok (.D 0 :: U1) L []) [target_tm]⊢⁺ (cfg_DB_tok U1 L [(0, 0), (0, 0)])
br0_step_nil_D1
    (U1 : List LTok) (L : List (ℕ × ℕ)) : (cfg_BR0_tok (.D 1 :: U1) L []) [target_tm]⊢⁺ (cfg_DB_tok U1 L [(0, 0), (1, 0), (0, 0)])
br0_step_nil_Da2
    (a : ℕ) (U1 : List LTok) (L : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR0_tok (.D (a + 2) :: U1) L []) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
db_phase
    ∀ (n : ℕ) (U : List LTok) (L R : List (ℕ × ℕ)), U.length ≤ n → isAllDig U = false → (∃ cfg', ((cfg_DB_tok U L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)) ∨ (∃ U' R', ((cfg_DB_tok U L R) [target_tm]⊢⁺ (cfg_BR0_tok U' L R')) ∧ isAllDig U' = false ∧ (zTotal U' R' < zTotal U R ∨ (zTotal U' R' = zTotal U R ∧ countW1 R' < countW1 R) ∨ (zTotal U' R' = zTotal U R ∧ countW1 R' = countW1 R ∧ PrefixDecr (chargesU U') (chargesU U))))
br0_loop_Z
    (L : List (ℕ × ℕ)) (Z : ℕ) : ∀ U R, zTotal U R = Z → isAllDig U = false → ∃ cfg', ((cfg_BR0_tok U L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
stepStar_refl
    (c : Cfg (Fin 2) (Fin 6)) : c [target_tm]⊢* c
br0_step_R_drain
    (k a b : ℕ) (U : List LTok) (L R1 : List (ℕ × ℕ)) : (cfg_BR0_tok U L ((a + k, b) :: R1)) [target_tm]⊢* cfg_BR0_tok (List.replicate k LTok.Z ++ U) L ((a, b) :: R1)
br0_step_R_0_0_drain
    (k : ℕ) (U : List LTok) (L R1 : List (ℕ × ℕ)) : (cfg_BR0_tok U L (List.replicate k (0, 0) ++ R1)) [target_tm]⊢* cfg_BR0_tok (List.replicate k (LTok.D 0) ++ U) L R1
db_step_D0_D0_drain
    (k : ℕ) (U2 : List LTok) (L R : List (ℕ × ℕ)) : (cfg_DB_tok (List.replicate (2 * k) (LTok.D 0) ++ U2) L R) [target_tm]⊢* cfg_DB_tok U2 L (List.replicate k (0, 2) ++ R)
db_step_D2_drain
    (k : ℕ) (U1 : List LTok) (L R : List (ℕ × ℕ)) : (cfg_DB_tok (List.replicate k (LTok.D 2) ++ U1) L R) [target_tm]⊢* cfg_DB_tok U1 L (List.replicate (2 * k) (0, 0) ++ R)
mode_FB_n_n_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_FB_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_DB_n_n_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DB_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_CL_n_n_non_zero_nonhalting
    (L R : List (ℕ × ℕ)) (hL : ∀ b L', L ≠ (0, b) :: L') : ∃ cfg', ((cfg_CL_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_DL_n_n_le_zero_nonhalting
    (L R : List (ℕ × ℕ)) (hL : ∀ a b L', L ≠ (a + 1, b) :: L') : ∃ cfg', ((cfg_DL_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_BR_0_n_le_zero_nonhalting
    (L R : List (ℕ × ℕ)) (hR : ∀ a b R', R ≠ (a + 1, b) :: R') : ∃ cfg', ((cfg_BR_0_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
step_CL_zero_to_br0
    (b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_CL_n_n ((0, b) :: L) R) [target_tm]⊢⁺ cfg_BR0_tok [.Z] L R
mode_CL_zero_nil_nonhalting
    (b : ℕ) (L : List (ℕ × ℕ)) : (cfg_CL_n_n ((0, b) :: L) []) [target_tm]⊢⁺ cfg_FB_n_n (bumpHead L) [(0, 0), (0, 0)]
mode_CL_zero_01_nonhalting
    (b : ℕ) (L R' : List (ℕ × ℕ)) : (cfg_CL_n_n ((0, b) :: L) ((0, 1) :: R')) [target_tm]⊢⁺ cfg_FB_n_n (bumpHead L) ((0, 0) :: bumpHead R')
mode_CL_zero_02_nonhalting
    (b : ℕ) (L R' : List (ℕ × ℕ)) : (cfg_CL_n_n ((0, b) :: L) ((0, 2) :: R')) [target_tm]⊢⁺ cfg_FB_n_n (bumpHead L) ((0, 0) :: (0, 0) :: R')
counterexample_validStack62_DL_succ_halts
    (a : ℕ) (L R : List (ℕ × ℕ)) : ValidStack62 (cfg_DL_n_n ((a + 1, 0) :: L) R) ∧ ∃ cfg', ((cfg_DL_n_n ((a + 1, 0) :: L) R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack62_DB_zero_ge2_halts
    (a : ℕ) (L R : List (ℕ × ℕ)) : ValidStack62 (cfg_DB_n_n ((0, 0) :: (a + 2, 0) :: L) R) ∧ ∃ cfg', ((cfg_DB_n_n ((0, 0) :: (a + 2, 0) :: L) R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack62_DB_ge4_halts
    (a : ℕ) (L R : List (ℕ × ℕ)) : ValidStack62 (cfg_DB_n_n ((a + 4, 0) :: L) R) ∧ ∃ cfg', ((cfg_DB_n_n ((a + 4, 0) :: L) R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack62_BR0_ge2_nil_halts
    (a : ℕ) (L : List (ℕ × ℕ)) : ValidStack62 (cfg_BR_0_n ((a + 2, 0) :: L) []) ∧ ∃ cfg', ((cfg_BR_0_n ((a + 2, 0) :: L) []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack62_CL_ge3_nil_halts
    (a : ℕ) (L : List (ℕ × ℕ)) : ValidStack62 (cfg_CL_n_n ((a + 3, 0) :: L) []) ∧ ∃ cfg', ((cfg_CL_n_n ((a + 3, 0) :: L) []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
br0_00_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR0_tok [.Z] L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_FB_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_FB_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_CL_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CL_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_DB_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DB_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_DL_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DL_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_BR_0_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR_0_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
validStack62_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack62 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack62 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 D> 1` | 1 | 1 of 1 cells wrong, 7,894,758 times | `counterexample_validStack62_DL_succ_halts` |
| `1 1 1 0 B> 0` | 4 | 1 of 4 cells wrong, 10,173,249 times | `counterexample_validStack62_BR0_ge2_nil_halts` |
| `1 1 1 C> 1 0` | 5 | 1 of 4 cells wrong, 609,731 times | `counterexample_validStack62_CL_ge3_nil_halts` |
| `1 1 1 0 1 D> 0` | 5 | 1 of 5 cells wrong, 6,835,684 times | `counterexample_validStack62_DB_zero_ge2_halts` |
| `1 1 1 1 1 D> 0` | 7 | 1 of 5 cells wrong, 609,727 times | `counterexample_validStack62_DB_ge4_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 2420](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L2420): proved to halt together with `1RB0LD_0RC---_1LD0RF_0LE0RC_1RC1LF_0LA1LB`
- [verify/Eqv_v2.v, line 11310](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L11310): proved to halt together with `1LB0RD_0LC0RA_1RA1LD_0LF1LE_0RA---_1RE0LB`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Part of a family sharing one core: binary words between separators, where each separator triples what passes through. Conditional Rocq proofs exist; the missing piece is a bound on a cascade of carries.
- Tracker: simulated to: 1.0e13 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^283.0 steps (trusted).
- DeepMind states a deeper reach (10^1,068).
