# What others know about 1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RBHHH_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^3,358 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC`,
> a 5-mode (`LC`, `ZB`, `ZD`, `RB`, `RD`) asymmetric `(2, 1)`-separator pair-stack
> (`dSym = 1, sSym = 0`) discharged via the shared `BusyBeaver.RunWin` run-window engine.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack473
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack473 cfg₀
stepPlus_of_stepPlus_reachesTarget0
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : ReachesTarget0 c₂) : ∃ cfg', (c₁ [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
tok_C_nil
    (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .C [] W Rt) [target_tm]⊢* (evalTok .F [(2, 0)] W Rt)
tok_C_00
    (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .C ((0, 0) :: L) W Rt) [target_tm]⊢* (evalTok .C L (.B 0 :: W) Rt)
tok_C_01
    (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .C ((0, 1) :: L) W Rt) [target_tm]⊢* (evalTok .D (bumpHead L) (.B 0 :: .B 0 :: W) Rt)
tok_C_10
    (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .C ((1, 0) :: L) W Rt) [target_tm]⊢* (evalTok .C L (.B 1 :: W) Rt)
tok_C_11
    (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .C ((1, 1) :: L) W Rt) [target_tm]⊢* (evalTok .D (bumpHead L) (.B 0 :: .B 1 :: W) Rt)
tok_C_ge2
    (a b : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .C ((a + 2, b) :: L) W Rt) [target_tm]⊢* (evalTok .B ((0, 0) :: (0, 0) :: (a, b) :: L) W Rt)
tok_B_ZZ
    (bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .B ((0, bL) :: L) (.Z :: .Z :: W) Rt) [target_tm]⊢* (evalTok .C ((0, bL) :: L) W Rt)
tok_B_ZB_0
    (d : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .B ((0, 0) :: L) (.Z :: .B d :: W) Rt) [target_tm]⊢* (evalTok .C L (.B (d + 1) :: W) Rt)
tok_B_ZB_1
    (d : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .B ((0, 1) :: L) (.Z :: .B d :: W) Rt) [target_tm]⊢* (evalTok .D (bumpHead L) (.B 0 :: .B (d + 1) :: W) Rt)
tok_B_B0
    (bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .B ((0, bL) :: L) (.B 0 :: W) Rt) [target_tm]⊢* (evalTok .B ((0, 0) :: (0, bL) :: L) W Rt)
tok_B_Bge1
    (d bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .B ((0, bL) :: L) (.B (d + 1) :: W) Rt) [target_tm]⊢* (evalTok .F ((1, bL) :: L) (.B d :: W) Rt)
tok_D_ZZ
    (a bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .D ((a, bL) :: L) (.Z :: .Z :: W) Rt) [target_tm]⊢* (evalTok .B ((0, 0) :: (a, bL) :: L) W Rt)
tok_D_ZB0
    (a bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .D ((a, bL) :: L) (.Z :: .B 0 :: W) Rt) [target_tm]⊢* (evalTok .D ((0, 1) :: (a, bL) :: L) W Rt)
tok_D_ZB1
    (a bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .D ((a, bL) :: L) (.Z :: .B 1 :: W) Rt) [target_tm]⊢* (evalTok .B ((0, 0) :: (a + 2, bL) :: L) W Rt)
tok_D_ZBge2
    (a bL d : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .D ((a, bL) :: L) (.Z :: .B (d + 2) :: W) Rt) [target_tm]⊢* (evalTok .D ((a + 1, bL) :: L) (.B 0 :: .B d :: W) Rt)
tok_D_B0
    (a bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .D ((a, bL) :: L) (.B 0 :: W) Rt) [target_tm]⊢* (evalTok .F ((a + 2, bL) :: L) W Rt)
tok_D_B1
    (a bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .D ((a, bL) :: L) (.B 1 :: W) Rt) [target_tm]⊢* (evalTok .B ((0, 0) :: (a + 1, bL) :: L) W Rt)
tok_F_Z
    (a bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .F ((a + 1, bL) :: L) (.Z :: W) Rt) [target_tm]⊢* (evalTok .B ((0, 0) :: (a, bL) :: L) W Rt)
tok_F_B0
    (a bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .F ((a + 1, bL) :: L) (.B 0 :: W) Rt) [target_tm]⊢* (evalTok .D ((0, 0) :: (a + 1, bL) :: L) W Rt)
tok_F_B1
    (a bL : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .F ((a + 1, bL) :: L) (.B 1 :: W) Rt) [target_tm]⊢* (evalTok .C ((a + 1, bL) :: L) (.Z :: W) Rt)
tok_F_Bge2
    (a bL d : ℕ) (L : List (ℕ × ℕ)) (W : List Tok) (Rt : List (ℕ × ℕ)) : (evalTok .F ((a + 1, bL) :: L) (.B (d + 2) :: W) Rt) [target_tm]⊢* (evalTok .C ((a + 1, bL) :: L) (.B d :: W) Rt)
single_block_run
    (st : TMode) (a b : ℕ) (W : List Tok) (L_below Rt : List (ℕ × ℕ)) (hb2 : b < 2) (hval : ValidSB st a W) (hnc : isClean W = false) : ReachesTarget0 (evalTok st ((a, b) :: L_below) W Rt) ∨ ∃ W_out, ((evalTok st ((a, b) :: L_below) W Rt) [target_tm]⊢* PoppedCfg b L_below W_out Rt) ∧ PopSpec st a b W W_out
step_ZB
    (L R : List (ℕ × ℕ)) : (cfg_ZB L R) [target_tm]⊢⁺ cfg_LC L (bumpHead R)
step_LC_zero_s0
    (L R : List (ℕ × ℕ)) : (cfg_LC ((0, 0) :: L) R) [target_tm]⊢⁺ cfg_LC L ((0, 0) :: R)
drain_LC_zeros
    (k : ℕ) : ∀ (L R : List (ℕ × ℕ)), (cfg_LC (push00_473 (k + 1) L) R) [target_tm]⊢⁺ cfg_LC L (push00_473 (k + 1) R)
step_LC_one_s0
    (L R : List (ℕ × ℕ)) : (cfg_LC ((1, 0) :: L) R) [target_tm]⊢⁺ cfg_ZB ((0, 0) :: L) R
step_LC_one_s0_sweep
    (L R : List (ℕ × ℕ)) : (cfg_LC ((1, 0) :: L) R) [target_tm]⊢⁺ cfg_LC L ((0, 0) :: bumpHead R)
drain_LC_ones_s0
    (k : ℕ) : ∀ (L R : List (ℕ × ℕ)), (cfg_LC (push10_473 (k + 1) L) R) [target_tm]⊢⁺ cfg_LC L (iterBump00_473 (k + 1) R)
drain_RB_zeros
    (k : ℕ) : ∀ (a b : ℕ) (L R : List (ℕ × ℕ)), (cfg_RB ((a, b) :: L) (push00_473 (k + 1) R)) [target_tm]⊢⁺ cfg_RB (push00_473 (k + 1) ((a, b) :: L)) R
mode_ZB_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_ZB L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_LC_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_LC L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_ZD_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_ZD L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_RB_safe_nonhalting
    (L R : List (ℕ × ℕ)) (h : SafeRB473 L R) : ∃ cfg', ((cfg_RB L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_RD_safe_nonhalting
    (L R : List (ℕ × ℕ)) (h : SafeRD473 L R) : ∃ cfg', ((cfg_RD L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_RD_empty_turnaround
    (L : List (ℕ × ℕ)) : (cfg_RD L []) [target_tm]⊢⁺ cfg_LC ((0, 0) :: L) [(0, 0)]
mode_ZD_empty_turnaround
    (L : List (ℕ × ℕ)) : (cfg_ZD L []) [target_tm]⊢⁺ cfg_LC ((0, 0) :: L) [(0, 0)]
mode_RD_halt
    (L : List (ℕ × ℕ)) (d bR : ℕ) (R' : List (ℕ × ℕ)) : ∃ cfg', ((cfg_RD L ((d + 2, bR) :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_RB_one_ge2_halt
    (a b bR1 d bR2 : ℕ) (L' R'' : List (ℕ × ℕ)) : ∃ cfg', ((cfg_RB ((a, b) :: L') ((1, bR1) :: (d + 2, bR2) :: R'')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
single_block_run_aux
    ∀ (v0 : ℕ) (phi0 : ℕ) (st : TMode) (a b : ℕ) (W : List Tok) (L_below Rt : List (ℕ × ℕ)), vSB st a b W ≤ v0 → phiSB st a W ≤ phi0 → b < 2 → ValidSB st a W → isClean W = false → ReachesTarget0 (evalTok st ((a, b) :: L_below) W Rt) ∨ ∃ W_out, ((evalTok st ((a, b) :: L_below) W Rt) [target_tm]⊢* PoppedCfg b L_below W_out Rt) ∧ PopSpec st a b W W_out
mode_ZB_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_ZB L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_LC_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_LC L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_ZD_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_ZD L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_RD_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_RD L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_RB_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_RB L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
step_RB_cons_zero
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_RB ((a, b) :: L) ((0, 0) :: R)) [target_tm]⊢⁺ cfg_RB ((0, 0) :: (a, b) :: L) R
validStack473_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack473 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack473 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `D> 1 1 1` | 2 | 1 of 2 cells wrong, 39,516 times | `mode_RD_halt` |
| `1 B> 1 1 0 1 1 1` | 7 | 1 of 6 cells wrong, 11,219 times | `mode_RB_one_ge2_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 17060](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L17060): proved to halt together with `1RB0RC_0LA0RE_1RD---_1LE0LF_1RF0LD_0RB1RA`
- [verify/RWLAccHaltv6.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWLAccHaltv6.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Chaotic Bell Class 2.
- Newer tracker: One table with 57 to 65 segments on the tape.
- Tracker: simulated to: 5.2e79 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^14.3 steps (trusted).
- DeepMind states a deeper reach (10^3,358).
