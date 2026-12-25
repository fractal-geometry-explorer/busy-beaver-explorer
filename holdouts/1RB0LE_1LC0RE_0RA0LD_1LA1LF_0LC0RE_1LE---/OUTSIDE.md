# What others know about 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LEHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LEHHH.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^85.8 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof (with backward-compatible `IsStackCryptid` corollary)
> for the 6-state, 2-symbol Busy Beaver holdout `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---`.
>
> Single-mode (`M0`) interleaved `(4, 4)` multi-layer pair-stack odometer from the
> hard multi-layer stack cluster, upgraded to full `HasStackReduction` with non-trivial
> blank-tape multi-block reachability and explicit stack-transfer transitions.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 5 longer or further statements are only in the file.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
E_wipe_ones_right
    ∀ (k : ℕ) (l tR : tape), (⟨some E, ⟨1, l, (([1] ^ k) +> (0 >> tR))⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some A, ⟨0, ([0] ^ (k + 1)) +> l, tR⟩⟩
A_wipe_ones
    (n : ℕ) (tL tR : tape) : (⟨some A, ⟨0, tL, 1 >> (([1] ^ (n + 1)) +> (0 >> tR))⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some A, ⟨0, ([0] ^ (n + 2)) +> (1 >> tL), tR⟩⟩
P_step_0_rec
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (b : ℕ) (hb : b % 4 = 0) (R_tail : List (ℕ × ℕ)) (hR : R_tail ≠ []) : (P_cfg L'' W ((0, b) :: R_tail)) [target_tm]⊢⁺ P_cfg L'' (0 :: 1 :: W) R_tail
P_step_0_other
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (b : ℕ) (R_tail : List (ℕ × ℕ)) (h : R_tail = [] ∨ b % 4 ≠ 0) : (P_cfg L'' W ((0, b) :: R_tail)) [target_tm]⊢⁺ F_cfg .F00 L'' W ((0, 0) :: peelInner b R_tail)
P_step_ge1_pre
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (k b : ℕ) (R_tail : List (ℕ × ℕ)) : (P_cfg L'' W ((k + 1, b) :: R_tail)) [target_tm]⊢⁺ ⟨some A, ⟨0, (([0] ^ (k + 2)) ++ (1 :: W)) +> wall L'', encTail (peelSep b R_tail)⟩⟩
A_peel_two_zeros
    (tL_rest tP : tape) : (⟨some A, ⟨0, 0 >> 0 >> tL_rest, 0 >> tP⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some A, ⟨0, tL_rest, 1 >> 0 >> 1 >> tP⟩⟩
F00_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F00 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F01 L'' W (R)
F01_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F01 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F02 L'' W (bumpHead R)
F02_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F02 L'' (0 :: W) R) [target_tm]⊢⁺ P_cfg L'' (0 :: 1 :: W) (R)
F03_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F03 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F04 L'' W (R)
F04_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F04 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F00 L'' W ((0, 0) :: (0, 0) :: R)
F05_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F05 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F06 L'' W (R)
F06_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F06 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F07 L'' W ((1, 2) :: R)
F07_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F07 L'' (0 :: W) R) [target_tm]⊢⁺ P_cfg L'' (0 :: W) (R)
F08_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F08 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F09 L'' W (R)
F09_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F09 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F00 L'' W ((0, 0) :: bumpHead R)
F10_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F10 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F11 L'' W (R)
F11_bit0
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F11 L'' (0 :: W) R) [target_tm]⊢⁺ F_cfg .F07 L'' W ((1, 1) :: R)
F00_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F00 L'' (1 :: W) R) [target_tm]⊢⁺ P_cfg L'' (0 :: W) (R)
F01_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F01 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F03 L'' W (R)
F02_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F02 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F00 L'' W ((0, 0) :: R)
F03_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F03 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F05 L'' W (R)
F04_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F04 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F00 L'' W ((0, 2) :: R)
F06_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F06 L'' (1 :: W) R) [target_tm]⊢⁺ P_cfg L'' (0 :: W) ((0, 0) :: (0, 0) :: R)
F07_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F07 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F08 L'' W (R)
F08_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F08 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F10 L'' W (R)
F09_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F09 L'' (1 :: W) R) [target_tm]⊢⁺ F_cfg .F00 L'' W ((0, 1) :: R)
F11_bit1
    (L'' : List (ℕ × ℕ)) (W : List (Fin 2)) (R : List (ℕ × ℕ)) : (F_cfg .F11 L'' (1 :: W) R) [target_tm]⊢⁺ P_cfg L'' (0 :: W) ((0, 0) :: bumpHead R)
step_zeros_c1
    ∀ (m : ℕ) {start : Cfg (Fin 2) (Fin 6)} {L'' : List (ℕ × ℕ)} {W_rest : List (Fin 2)} {B W_max : ℕ} {s : FState} {R₁ : List (ℕ × ℕ)}, (start [target_tm]⊢⁺ F_cfg s L'' (([0] ^ m) ++ W_rest) R₁) → R₁ ≠ [] → w R₁ + C1 s ≤ B → B + m ≤ W_max → (∀ R', R' ≠ [] → w R' < W_max → Qz R') → (∀ R', R' ≠ [] → w R' < W_max → Qz1 R') → Stage3Out start L'' W_rest (B + m) C1
F00_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F00 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 3) :: tailAsRight L'') ((0, 0) :: R)
F01_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F01 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 2) :: tailAsRight L'') ((1, 0) :: bumpHead R)
F02_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F02 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 0) :: (0, 3) :: tailAsRight L'') (rightAsTail R)
F03_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F03 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 2) :: tailAsRight L'') ((1, 2) :: R)
F04_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F04 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 0) :: (0, 3) :: tailAsRight L'') ((0, 1) :: R)
F05_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F05 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 2) :: tailAsRight L'') ((2, 2) :: R)
F06_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F06 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 3) :: tailAsRight L'') ((2, 2) :: R)
F07_p_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F07 L'' [] R) [target_tm]⊢⁺ P_cfg L'' [] R
F08_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F08 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 2) :: tailAsRight L'') ((1, 1) :: R)
F09_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F09 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 0) :: (0, 3) :: tailAsRight L'') ((0, 0) :: R)
F10_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F10 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 2) :: tailAsRight L'') ((2, 1) :: R)
F11_exit
    (L'' R : List (ℕ × ℕ)) : (F_cfg .F11 L'' [] R) [target_tm]⊢⁺ cfg_M0 ((0, 3) :: tailAsRight L'') ((2, 1) :: R)
P_drain_zeros
    ∀ (k : ℕ) {start : Cfg (Fin 2) (Fin 6)} (L'' R : List (ℕ × ℕ)), R ≠ [] → (start [target_tm]⊢⁺ P_cfg L'' ([0] ^ k) R) → ∃ cfg', (start [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
M0_nil
    (L : List (ℕ × ℕ)) : (cfg_M0 L []) [target_tm]⊢⁺ cfg_D 0 L []
M0_zero
    (L : List (ℕ × ℕ)) (bR : ℕ) (R' : List (ℕ × ℕ)) : (cfg_M0 L ((0, bR) :: R')) [target_tm]⊢⁺ cfg_D 0 L (peelSep bR R')
M0_one
    (L : List (ℕ × ℕ)) (bR : ℕ) (R' : List (ℕ × ℕ)) : (cfg_M0 L ((1, bR) :: R')) [target_tm]⊢⁺ cfg_M0 ((0, 0) :: tailAsRight L) (peelSep bR R')
M0_two
    (L : List (ℕ × ℕ)) (bR : ℕ) (R' : List (ℕ × ℕ)) : (cfg_M0 L ((2, bR) :: R')) [target_tm]⊢⁺ cfg_M0 ((0, 1) :: tailAsRight L) (peelSep bR R')
M0_three
    (L : List (ℕ × ℕ)) (bR : ℕ) (R' : List (ℕ × ℕ)) : (cfg_M0 L ((3, bR) :: R')) [target_tm]⊢⁺ cfg_M0 ((0, 2) :: tailAsRight L) (peelSep bR R')
M0_four
    (L : List (ℕ × ℕ)) (bR : ℕ) (R' : List (ℕ × ℕ)) : (cfg_M0 L ((4, bR) :: R')) [target_tm]⊢⁺ cfg_M0 ((0, 3) :: tailAsRight L) (peelSep bR R')
M0_add5_pre
    (L : List (ℕ × ℕ)) (k bR : ℕ) (R' : List (ℕ × ℕ)) : (cfg_M0 L ((k + 5, bR) :: R')) [target_tm]⊢⁺ ⟨some A, ⟨0, ([0] ^ k) +> wall L, encTail (peelSep bR R')⟩⟩
D_leaf_00
    (tL rD : tape) : ((0 >> 0 >> tL) <{{D}} rD) [target_tm]⊢⁺ ⟨some A, ⟨0, tL, 1 >> rD⟩⟩
D_leaf_0100
    (tL rD : tape) : ((0 >> 1 >> 0 >> 0 >> tL) <{{D}} rD) [target_tm]⊢⁺ ⟨some A, ⟨0, 0 >> tL, 0 >> 1 >> rD⟩⟩
D_leaf_0101
    (tL rD : tape) : ((0 >> 1 >> 0 >> 1 >> tL) <{{D}} rD) [target_tm]⊢⁺ (tL <{{D}} (0 >> 0 >> 0 >> 1 >> rD))
D_leaf_011
    (tL rD : tape) : ((0 >> 1 >> 1 >> tL) <{{D}} rD) [target_tm]⊢⁺ ⟨some A, ⟨0, 0 >> tL, 1 >> rD⟩⟩
D_leaf_11
    (tL rD : tape) : ((1 >> 1 >> tL) <{{D}} rD) [target_tm]⊢⁺ ((1 >> tL) <{{F}} (1 >> rD))
D_step_one
    (c : ℕ) (hc : c < 4) (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_D c L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone ∨ (∃ L'' R_P, R_P ≠ [] ∧ cfg' = P_cfg L'' [] R_P) ∨ (∃ c' L' R', c' < 4 ∧ L'.length < L.length ∧ cfg' = cfg_D c' L' R'))
stage1_step_all
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_M0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone ∨ ∃ L' R', cfg' = cfg_D 0 L' R')
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
stage3_closed_aux
    (W_val : ℕ) : ∀ L'' R, R ≠ [] → w R = W_val → ∃ cfg', ((P_cfg L'' [] R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stage3_closed
    (L'' R : List (ℕ × ℕ)) (hR : R ≠ []) : ∃ cfg', ((P_cfg L'' [] R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_Misc.v, line 1316](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc.v#L1316): proved to halt together with `1RB1RF_1LC0RD_1RE0LD_0RE0LD_0LB0RA_1RD---`
- [verify/Eqv_v2.v, line 11580](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L11580): proved to halt together with `1LB0RD_0RC0LE_1RA0LD_0LB0RD_1LC1LF_1LD---`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Part of a family sharing one core: binary words between separators, where each separator triples what passes through. Conditional Rocq proofs exist; the missing piece is a bound on a cascade of carries.
- Tracker: simulated to: 2.0e13 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^9.6 steps (trusted).
- DeepMind states a deeper reach (10^85.8).
