# What others know about 1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0REHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0REHHH.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^265.9 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof (with backward-compatible `IsStackCryptid` corollary)
> for the 6-state, 2-symbol Busy Beaver holdout `1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---`.
>
> Single-mode (`M0`) interleaved `(4, 4)` multi-layer pair-stack odometer from the
> hard multi-layer stack cluster, upgraded to full `HasStackReduction` with non-trivial
> blank-tape multi-block reachability and explicit stack-transfer transitions.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 5 longer or further statements are only in the file.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack223
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack223 cfg₀
M0_nil
    (L : List (ℕ × ℕ)) : (cfg_M0 L []) [target_tm]⊢⁺ cfg_D 0 L []
M0_zero
    (L : List (ℕ × ℕ)) (bR : ℕ) (R' : List (ℕ × ℕ)) : (cfg_M0 L ((0, bR) :: R')) [target_tm]⊢⁺ cfg_D 0 L (peelSep bR R')
M0_one
    (L : List (ℕ × ℕ)) (bR : ℕ) (R' : List (ℕ × ℕ)) : (cfg_M0 L ((1, bR) :: R')) [target_tm]⊢⁺ cfg_M0 ((0, 0) :: tailAsRight L) (peelSep bR R')
M0_two
    (L : List (ℕ × ℕ)) (bR : ℕ) (R' : List (ℕ × ℕ)) : (cfg_M0 L ((2, bR) :: R')) [target_tm]⊢⁺ cfg_M0 ((0, 1) :: tailAsRight L) (peelSep bR R')
M0_three_lt3
    (L : List (ℕ × ℕ)) (bR : ℕ) (hb : bR % 4 < 3) (R' : List (ℕ × ℕ)) : (cfg_M0 L ((3, bR) :: R')) [target_tm]⊢⁺ cfg_M0 ((0, 0) :: tailAsRight L) (pushZeroSep (bR % 4 + 1) R')
M0_three_eq3_nil
    (L : List (ℕ × ℕ)) (bR : ℕ) (hb : bR % 4 = 3) : (cfg_M0 L [(3, bR)]) [target_tm]⊢⁺ cfg_M0 ((0, 0) :: tailAsRight L) []
M0_add4
    (L : List (ℕ × ℕ)) (d bR : ℕ) (R' : List (ℕ × ℕ)) : (cfg_M0 L ((d + 4, bR) :: R')) [target_tm]⊢⁺ cfg_M0 ((0, 0) :: tailAsRight L) ((0, 0) :: (d, bR) :: R')
stage1_step
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_M0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ ∃ L' R', cfg' = cfg_D 0 L' R')
D_leaf_00
    (tL rD : tape) : ((0 >> 0 >> tL) <{{D}} rD) [target_tm]⊢⁺ ⟨some A, ⟨0, tL, 1 >> rD⟩⟩
D_leaf_0100
    (tL rD : tape) : ((0 >> 1 >> 0 >> 0 >> tL) <{{D}} rD) [target_tm]⊢⁺ ⟨some A, ⟨0, 0 >> tL, 0 >> 1 >> rD⟩⟩
D_leaf_0101
    (tL rD : tape) : ((0 >> 1 >> 0 >> 1 >> tL) <{{D}} rD) [target_tm]⊢⁺ (tL <{{D}} (0 >> 0 >> 0 >> 1 >> rD))
D_leaf_011
    (tL rD : tape) : ((0 >> 1 >> 1 >> tL) <{{D}} rD) [target_tm]⊢⁺ ⟨some A, ⟨0, 0 >> tL, 1 >> rD⟩⟩
D_leaf_10
    (tL rD : tape) : ((1 >> 0 >> tL) <{{D}} rD) [target_tm]⊢⁺ ⟨some A, ⟨0, 0 >> tL, rD⟩⟩
D_leaf_11
    (tL rD : tape) : ((1 >> 1 >> tL) <{{D}} rD) [target_tm]⊢⁺ ((1 >> tL) <{{F}} (0 >> rD))
D_step_one
    (c : ℕ) (hc : c < 4) (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_D c L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone ∨ (∃ L'' R_P, R_P ≠ [] ∧ cfg' = P_cfg L'' [] R_P) ∨ (∃ c' L' R', c' < 4 ∧ L'.length < L.length ∧ cfg' = cfg_D c' L' R'))
P_step_0_rec
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (b : ℕ) (hb : b % 4 = 0) (R_tail : List (ℕ × ℕ)) (hR : R_tail ≠ []) : (P_cfg L'' W ((0, b) :: R_tail)) [target_tm]⊢⁺ P_cfg L'' (0 :: 1 :: W) R_tail
P_step_0_other
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (b : ℕ) (R_tail : List (ℕ × ℕ)) (h : R_tail = [] ∨ b % 4 ≠ 0) : (P_cfg L'' W ((0, b) :: R_tail)) [target_tm]⊢⁺ F_cfg .F00 L'' W ((0, 0) :: peelInner b R_tail)
P_step_1_rec
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (b : ℕ) (hb : b % 4 = 0) (R_tail : List (ℕ × ℕ)) (hR : R_tail ≠ []) : (P_cfg L'' W ((1, b) :: R_tail)) [target_tm]⊢⁺ P_cfg L'' (0 :: 0 :: 1 :: W) R_tail
P_step_1_other
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (b : ℕ) (R_tail : List (ℕ × ℕ)) (h : R_tail = [] ∨ b % 4 ≠ 0) : (P_cfg L'' W ((1, b) :: R_tail)) [target_tm]⊢⁺ P_cfg L'' (1 :: W) ((0, 0) :: peelInner b R_tail)
P_step_ge2
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (a b : ℕ) (R_tail : List (ℕ × ℕ)) : (P_cfg L'' W ((a + 2, b) :: R_tail)) [target_tm]⊢⁺ F_cfg .F00 L'' W ((0, 0) :: (a, b) :: R_tail)
F00_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F00 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F02 L'' W R
F01_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F01 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F04 L'' W ((0, 1) :: R)
F02_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F02 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F04 L'' W (bumpHead R)
F04_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F04 L'' (0 :: W) R) [target_tm]⊢⁺ P_cfg L'' (0 :: 1 :: W) R
F05_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F05 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F07 L'' W R
F07_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F07 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F00 L'' W ((0, 0) :: (0, 0) :: R)
F00_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F00 L'' (1 :: W) R) [target_tm]⊢⁺ P_cfg L'' (0 :: W) R
F02_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F02 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F05 L'' W R
F04_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F04 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F00 L'' W ((0, 0) :: R)
F05_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F05 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F01 L'' W R
F07_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F07 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F00 L'' W ((0, 2) :: R)
F00_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F00 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 3) :: tailAsRight L'') ((0, 0) :: R)
F01_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F01 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 0) :: (0, 0) :: (0, 2) :: tailAsRight L'') ((0, 0) :: R)
F02_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F02 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 2) :: tailAsRight L'') ((1, 0) :: bumpHead R)
F04_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F04 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 0) :: (0, 3) :: tailAsRight L'') (rightAsTail R)
F05_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F05 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 2) :: tailAsRight L'') ((1, 2) :: R)
F07_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F07 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 0) :: (0, 3) :: tailAsRight L'') ((0, 1) :: R)
F_exit_all
    (s : FState) (L'' R : List (ℕ × ℕ)) : ∃ L_out R_out, (F_cfg s L'' [] R) [target_tm]⊢⁺ cfg_M0 L_out R_out
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
P_drain_0_rec_steps
    (k : ℕ) (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R_tail : List (ℕ × ℕ)) (hR : R_tail ≠ []) : (P_cfg L'' W (List.replicate k (0, 0) ++ R_tail)) [target_tm]⊢* P_cfg L'' ((fun w => 0 :: 1 :: w)^[k] W) R_tail
P_drain_1_rec_steps
    (k : ℕ) (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R_tail : List (ℕ × ℕ)) (hR : R_tail ≠ []) : (P_cfg L'' W (List.replicate k (1, 0) ++ R_tail)) [target_tm]⊢* P_cfg L'' ((fun w => 0 :: 0 :: 1 :: w)^[k] W) R_tail
D_pop_double_zero
    (c : ℕ) (hc : c < 4) (L_rest R : List (ℕ × ℕ)) (hL : L_rest ≠ []) : (cfg_D c ((0, 0) :: (0, 0) :: L_rest) R) [target_tm]⊢⁺ cfg_D 2 L_rest ((0, c) :: tailAsRight R)
D_drain_double_zero_steps
    (k : ℕ) (L_rest R : List (ℕ × ℕ)) (hL : L_rest ≠ []) : (cfg_D 2 (List.replicate (2 * k) (0, 0) ++ L_rest) R) [target_tm]⊢* cfg_D 2 L_rest ((fun r => (0, 2) :: tailAsRight r)^[k] R)
D_nil_return
    (c : ℕ) (hc : c < 4) (R : List (ℕ × ℕ)) : (cfg_D c [] R) [target_tm]⊢⁺ cfg_M0 [] ((1, c) :: tailAsRight R)
mode_M0_head_one_nonhalting
    (L : List (ℕ × ℕ)) (bR : ℕ) (R' : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .M0 L ((1, bR) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_M0_head_two_nonhalting
    (L : List (ℕ × ℕ)) (bR : ℕ) (R' : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .M0 L ((2, bR) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_M0_head_add4_nonhalting
    (L : List (ℕ × ℕ)) (d bR : ℕ) (R' : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .M0 L ((d + 4, bR) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_M0_nil_nil_nonhalting
    ∃ cfg', ((evalStackCfg .M0 [] []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
cfg_M0_nil_nil_reaches_validStack223
    ∃ cfg', ((evalStackCfg .M0 [] []) [target_tm]⊢⁺ cfg') ∧ ValidStack223 cfg'
stack_system_steps_to_validStack223
    ∀ cfg, IsInStackSystem cfg → ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack223 cfg' ∨ (step target_tm cfg').isNone)
mode_M0_head_three_lt3_nonhalting
    (L : List (ℕ × ℕ)) (bR : ℕ) (hb : bR % 4 < 3) (R' : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .M0 L ((3, bR) :: R')) [target_tm]⊢⁺ cfg') ∧ ValidStack223 cfg'
mode_M0_head_three_eq3_nil_nonhalting
    (L : List (ℕ × ℕ)) (bR : ℕ) (hb : bR % 4 = 3) : ∃ cfg', ((evalStackCfg .M0 L [(3, bR)]) [target_tm]⊢⁺ cfg') ∧ ValidStack223 cfg'
D_singleton_zero_return
    (c : ℕ) (hc : c < 4) (b₁ : ℕ) (R : List (ℕ × ℕ)) : (cfg_D c [(0, b₁)] R) [target_tm]⊢⁺ cfg_M0 [] ((1, c) :: tailAsRight R)
mode_M0_singleton_zero_nil_nonhalting
    (b₁ : ℕ) : ∃ cfg', ((evalStackCfg .M0 [(0, b₁)] []) [target_tm]⊢⁺ cfg') ∧ ValidStack223 cfg'
D_head_ge2_halts
    (c : ℕ) (a₁' b₁ : ℕ) (L' R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_D c ((a₁' + 2, b₁) :: L') R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone = true
counterexample_validStack223_M0_left_ge2_nil_halts
    (a₁' b₁ : ℕ) (L' : List (ℕ × ℕ)) : ValidStack223 (evalStackCfg .M0 ((a₁' + 2, b₁) :: L') []) ∧ ∃ cfg', ((evalStackCfg .M0 ((a₁' + 2, b₁) :: L') []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone = true
counterexample_validStack223_M0_left_ge2_zero_halts
    (a₁' b₁ bR : ℕ) (L' R' : List (ℕ × ℕ)) : ValidStack223 (evalStackCfg .M0 ((a₁' + 2, b₁) :: L') ((0, bR) :: R')) ∧ ∃ cfg', ((evalStackCfg .M0 ((a₁' + 2, b₁) :: L') ((0, bR) :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone = true
M0_three_eq3_cons
    (L : List (ℕ × ℕ)) (bR : ℕ) (hb : bR % 4 = 3) (d₂ b₂ : ℕ) (R'' : List (ℕ × ℕ)) : (cfg_M0 L ((3, bR) :: (d₂, b₂) :: R'')) [target_tm]⊢⁺ cfg_D 0 ((0, 0) :: tailAsRight L) ((0, 3) :: (d₂, b₂) :: R'')
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 D> 1` | 1 | 1 of 1 cells wrong, 74 times | `D_head_ge2_halts` |
| `1 1 A> 0 0` | 4 | 1 of 3 cells wrong, 13,822,398 times | `counterexample_validStack223_M0_left_ge2_nil_halts`, `counterexample_validStack223_M0_left_ge2_zero_halts` |
| `1 1 1 0 A> 0 1 1 1` | 14 | 1 of 7 cells wrong, 2 times; always the cell 3 to the right | `counterexample_validStack223_M0_three_eq3_cons_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "Every change of stage returns to the stage layout": shows that form alone cannot prove it. These are DeepMind's own counterexamples: tapes inside the set of tapes they reason with that do halt. So the form of the tape alone cannot prove this condition; a proof has to use the sizes that occur in the run. They confirm that a change of stage has to be followed on real tapes.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv.v, line 658](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv.v#L658): proved to halt together with `1LB0RE_1RC0LE_0LC0RD_1RA---_0RF0LA_0LA1RC`
- [verify/Eqv.v, line 1990](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv.v#L1990): proved to halt together with `1LB0RF_1RC0LF_0LA1RD_0LD0RE_1RA---_0RC0LF`
- [verify/Eqv_v2.v, line 4580](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L4580): proved to halt together with `1LB0RD_0RC0LE_1RA0LD_0LB0RC_1LC0LF_0RD---`
- [verify/Eqv_v3.v, line 10971](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L10971): proved to halt together with `1LB0RE_1RC0LE_0LA0RD_1RA1RF_0RC0LA_1LA---`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Part of a family sharing one core: binary words between separators, where each separator triples what passes through. Conditional Rocq proofs exist; the missing piece is a bound on a cascade of carries.
- Tracker: simulated to: 2.8e13 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^11.0 steps (trusted).
- DeepMind states a deeper reach (10^265.9).
