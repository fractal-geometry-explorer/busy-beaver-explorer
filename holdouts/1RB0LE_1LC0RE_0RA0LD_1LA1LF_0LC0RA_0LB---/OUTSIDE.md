# What others know about 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LBHHH.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^696.7 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof (with backward-compatible `IsStackCryptid` corollary)
> for the 6-state, 2-symbol Busy Beaver holdout `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---`.
>
> Single-mode (`M0`) interleaved `(4, 4)` multi-layer pair-stack odometer from the
> hard multi-layer stack cluster, upgraded to full `HasStackReduction` with non-trivial
> blank-tape multi-block reachability and explicit stack-transfer transitions.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 30 longer or further statements are only in the file.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack325
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack325 cfg₀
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
D_leaf_10000
    (tL rD : tape) : ((1 >> 0 >> 0 >> 0 >> 0 >> tL) <{{D}} rD) [target_tm]⊢⁺ ⟨some A, ⟨0, 0 >> tL, 0 >> 0 >> 1 >> rD⟩⟩
D_leaf_10001
    (tL rD : tape) : ((1 >> 0 >> 0 >> 0 >> 1 >> tL) <{{D}} rD) [target_tm]⊢⁺ (tL <{{D}} (0 >> 0 >> 0 >> 0 >> 1 >> rD))
D_leaf_1001
    (tL rD : tape) : ((1 >> 0 >> 0 >> 1 >> tL) <{{D}} rD) [target_tm]⊢⁺ (tL <{{D}} (0 >> 1 >> 0 >> 1 >> rD))
D_leaf_101
    (tL rD : tape) : ((1 >> 0 >> 1 >> tL) <{{D}} rD) [target_tm]⊢⁺ ⟨some A, ⟨0, 0 >> tL, 1 >> rD⟩⟩
D_leaf_11
    (tL rD : tape) : ((1 >> 1 >> tL) <{{D}} rD) [target_tm]⊢⁺ ((1 >> tL) <{{F}} (1 >> rD))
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
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F01 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F03 L'' W ((0, 2) :: R)
F02_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F02 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F04 L'' W (bumpHead R)
F03_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F03 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F06 L'' W R
F04_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F04 L'' (0 :: W) R) [target_tm]⊢⁺ P_cfg L'' (0 :: 1 :: W) R
F05_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F05 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F07 L'' W R
F06_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F06 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F08 L'' W R
F07_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F07 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F00 L'' W ((0, 0) :: (0, 0) :: R)
F08_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F08 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F04 L'' W ((0, 0) :: R)
F09_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F09 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F04 L'' W R
F10_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F10 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F12 L'' W R
F11_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F11 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F03 L'' W ((0, 0) :: R)
F12_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F12 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F00 L'' W ((0, 0) :: (0, 1) :: R)
F13_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F13 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F03 L'' W ((0, 3) :: R)
F00_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F00 L'' (1 :: W) R) [target_tm]⊢⁺ P_cfg L'' (0 :: W) R
F02_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F02 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F05 L'' W R
F03_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F03 L'' (1 :: W) R) [target_tm]⊢⁺ P_cfg L'' (0 :: W) R
F04_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F04 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F00 L'' W ((0, 0) :: R)
F05_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F05 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F01 L'' W R
F06_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F06 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F09 L'' W ((0, 0) :: R)
F07_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F07 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F00 L'' W ((0, 2) :: R)
F08_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F08 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F10 L'' W R
F09_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F09 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F11 L'' W R
F10_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F10 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F13 L'' W R
F12_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F12 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F00 L'' W ((0, 3) :: R)
F00_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F00 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 3) :: tailAsRight L'') ((0, 0) :: R)
F01_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F01 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 1) :: tailAsRight L'') ((0, 1) :: (0, 2) :: R)
F02_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F02 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 2) :: tailAsRight L'') ((1, 0) :: bumpHead R)
F03_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F03 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 2) :: tailAsRight L'') ((0, 1) :: R)
F04_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F04 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 0) :: (0, 3) :: tailAsRight L'') (rightAsTail R)
F05_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F05 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 2) :: tailAsRight L'') ((1, 2) :: R)
F06_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F06 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 3) :: tailAsRight L'') ((0, 1) :: R)
F07_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F07 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 0) :: (0, 3) :: tailAsRight L'') ((0, 1) :: R)
F08_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F08 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 2) :: tailAsRight L'') ((1, 0) :: (0, 0) :: R)
F09_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F09 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 2) :: tailAsRight L'') ((1, 0) :: R)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 D> 1` | 1 | 1 of 1 cells wrong, 18 times | `D_head_ge2_halts` |
| `1 1 A> 0 0` | 4 | 1 of 3 cells wrong, 13,556,356 times | `counterexample_validStack325_M0_left_ge2_nil_halts`, `counterexample_validStack325_M0_left_ge2_zero_halts` |
| `1 1 1 0 A> 0 1 1 1` | 14 | 1 of 7 cells wrong, 2 times; always the cell 3 to the right | `counterexample_validStack325_M0_three_eq3_cons_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "Every change of stage returns to the stage layout": shows that form alone cannot prove it. These are DeepMind's own counterexamples: tapes inside the set of tapes they reason with that do halt. So the form of the tape alone cannot prove this condition; a proof has to use the sizes that occur in the run. They confirm that a change of stage has to be followed on real tapes.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_Misc.v, line 935](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc.v#L935): proved to halt together with `1RB1RF_1LC0RD_1RE0LD_0RE0LB_0LB0RA_0RC---`
- [verify/Eqv_Misc_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc_v2.v): the same table started in another state.
- [verify/Eqv_v2.v, line 10990](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L10990): proved to halt together with `1LB0RD_0RC0LE_1RA0LD_0LB0RC_1LC1LF_0LA---`
- [verify/Eqv_v4.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v4.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Part of a family sharing one core: binary words between separators, where each separator triples what passes through. Conditional Rocq proofs exist; the missing piece is a bound on a cascade of carries.
- Tracker: simulated to: 9.2e12 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^9.6 steps (trusted).
- DeepMind states a deeper reach (10^696.7).
