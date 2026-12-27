# What others know about 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LDHHH_0LB1LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LDHHH_0LB1LA.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^52.8 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
cyc_R_B_1_11_11_1
    (n : ℕ) : ∀ (T S : tape), (⟨some B, ⟨1, T, ([1] ^ n) +> S⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢* ⟨some B, ⟨1, ([1] ^ n) +> T, S⟩⟩
cyc_R_C_1_11_01_1
    (n : ℕ) : ∀ (T S : tape), (⟨some C, ⟨1, T, ([1] ^ n) +> S⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢* ⟨some C, ⟨1, ([0] ^ n) +> T, S⟩⟩
cyc_L_D_0_02_12_2
    (n : ℕ) : ∀ (T S : tape), (⟨some D, ⟨0, ([0] ^ (2 * n)) +> S, T⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢* ⟨some D, ⟨0, S, ([1] ^ (2 * n)) +> T⟩⟩
cyc_L_E_0_02_12_2
    (n : ℕ) : ∀ (T S : tape), (⟨some E, ⟨0, ([0] ^ (2 * n)) +> S, T⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢* ⟨some E, ⟨0, S, ([1] ^ (2 * n)) +> T⟩⟩
walk_A_pairs
    (m : ℕ) : ∀ (S : tape) (R : List (ℕ × ℕ)), (⟨some A, ⟨1, ([1] ^ (2 * m)) +> S, encRight R⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢* ⟨some A, ⟨1, S, encRight (prependZeroBlocks m R)⟩⟩
carry_d0_plus
    (a0 z0 : ℕ) (U1 L3 : List (ℕ × ℕ)) (bR d2 b2 : ℕ) (R2 : List (ℕ × ℕ)) (hbR : bR % 2 = 0) : (cfg_CR_U ((a0, z0) :: U1) L3 ((0, bR) :: (d2, b2) :: R2)) [target_tm]⊢⁺ cfg_CR_U ((a0 + 2, z0) :: U1) L3 ((d2, b2) :: R2)
carry_d0
    (a0 z0 : ℕ) (U1 L3 : List (ℕ × ℕ)) (bR d2 b2 : ℕ) (R2 : List (ℕ × ℕ)) (hbR : bR % 2 = 0) : (cfg_CR_U ((a0, z0) :: U1) L3 ((0, bR) :: (d2, b2) :: R2)) [target_tm]⊢* cfg_CR_U ((a0 + 2, z0) :: U1) L3 ((d2, b2) :: R2)
carry_dsucc
    (d' : ℕ) (U L3 : List (ℕ × ℕ)) (bR d2 b2 : ℕ) (R2 : List (ℕ × ℕ)) (hbR : bR % 2 = 0) : (cfg_CR_U U L3 ((d' + 1, bR) :: (d2, b2) :: R2)) [target_tm]⊢⁺ cfg_CR_U ((1, d') :: U) L3 ((d2, b2) :: R2)
carry_zero_blocks
    (m : ℕ) : ∀ (a0 z0 : ℕ) (U1 L3 : List (ℕ × ℕ)) (db bb : ℕ) (Rb : List (ℕ × ℕ)), (cfg_CR_U ((a0, z0) :: U1) L3 (prependZeroBlocks m ((db, bb) :: Rb))) [target_tm]⊢* cfg_CR_U ((a0 + 2 * m, z0) :: U1) L3 ((db, bb) :: Rb)
carry_to_reduced
    ∀ (R : List (ℕ × ℕ)) (a0 z0 : ℕ) (U1 L3 : List (ℕ × ℕ)), ∃ a0' z0' U1' R', ((cfg_CR_U ((a0, z0) :: U1) L3 R) [target_tm]⊢* cfg_CR_U ((a0', z0') :: U1') L3 R') ∧ IsReducedR R' ∧ remTailLen R' = remTailLen R ∧ ((∀ p ∈ (a0', z0') :: U1', p.2 < 4) ∨ (∃ p ∈ (a0', z0') :: U1', p.2 ≥ 4))
d1_a0_z0
    (a1 z1 : ℕ) (U2 L3 : List (ℕ × ℕ)) (d_acc w : ℕ) (R_next : List (ℕ × ℕ)) (hw : w = 0 ∨ w = 1) : (cfg_D1 ((0, 0) :: (a1, z1) :: U2) L3 d_acc w R_next) [target_tm]⊢* cfg_CR_U ((a1 + 1, z1) :: U2) L3 ((d_acc, w) :: R_next)
d1_a0_z1
    (a1 z1 : ℕ) (U2 L3 : List (ℕ × ℕ)) (d_acc w : ℕ) (R_next : List (ℕ × ℕ)) (hw : w = 0 ∨ w = 1) : (cfg_D1 ((0, 1) :: (a1, z1) :: U2) L3 d_acc w R_next) [target_tm]⊢* cfg_CR_U ((a1 + 2, z1) :: U2) L3 ((d_acc, w) :: R_next)
d1_a0_zge2
    (z' : ℕ) (U1 L3 : List (ℕ × ℕ)) (d_acc w : ℕ) (R_next : List (ℕ × ℕ)) (hw : w = 0 ∨ w = 1) : (cfg_D1 ((0, z' + 2) :: U1) L3 d_acc w R_next) [target_tm]⊢* cfg_CR_U ((1, z') :: U1) L3 ((d_acc, w) :: R_next)
d1_a1_w0
    (z0 : ℕ) (U1 L3 : List (ℕ × ℕ)) (d_acc : ℕ) (R_next : List (ℕ × ℕ)) : (cfg_D1 ((1, z0) :: U1) L3 d_acc 0 R_next) [target_tm]⊢* (⟨some C, ⟨(encRight R_next).head, ([1] ^ (d_acc + 4)) +> (([0] ^ z0) +> encLeftU U1 L3), (encRight R_next).tail⟩⟩ : Cfg (Fin 2) (Fin 6))
d1_a1_w1
    (z0 : ℕ) (U1 L3 : List (ℕ × ℕ)) (d_acc : ℕ) (d3 b3 : ℕ) (R3 : List (ℕ × ℕ)) : (cfg_D1 ((1, z0) :: U1) L3 d_acc 1 ((d3, b3) :: R3)) [target_tm]⊢* (⟨some C, ⟨(encRight ((d3, b3) :: R3)).head, ([1] ^ (d_acc + 5)) +> (([0] ^ z0) +> encLeftU U1 L3), (encRight ((d3, b3) :: R3)).tail⟩⟩ : Cfg (Fin 2) (Fin 6))
d1_a_odd_ge3
    (m' z0 : ℕ) (U1 L3 : List (ℕ × ℕ)) (d_acc w : ℕ) (R_next : List (ℕ × ℕ)) (hw : w = 0 ∨ w = 1) : (cfg_D1 ((2 * m' + 3, z0) :: U1) L3 d_acc w R_next) [target_tm]⊢* (⟨some C, ⟨(encRight (prependZeroBlocks m' ((d_acc + 1, w) :: R_next))).head, 1 >> 1 >> 1 >> (([0] ^ z0) +> encLeftU U1 L3), (encRight (prependZeroBlocks m' ((d_acc + 1, w) :: R_next))).tail⟩⟩ : Cfg (Fin 2) (Fin 6))
d1_a_even_ge2_prefix
    (m z0 : ℕ) (U1 L3 : List (ℕ × ℕ)) (d_acc w : ℕ) (R_next : List (ℕ × ℕ)) (hw : w = 0 ∨ w = 1) : (cfg_D1 ((2 * m + 2, z0) :: U1) L3 d_acc w R_next) [target_tm]⊢* ⟨some A, ⟨1, 0 >> (([0] ^ z0) +> encLeftU U1 L3), encRight (prependZeroBlocks m ((d_acc + 1, w) :: R_next))⟩⟩
drain_r_nil
    (a0 z0 : ℕ) (U1 L3 : List (ℕ × ℕ)) : (cfg_CR_U ((a0, z0) :: U1) L3 []) [target_tm]⊢⁺ cfg_D1 ((a0, z0) :: U1) L3 2 0 []
drain_even_halts
    (a0 z0 k : ℕ) (U1 L3 : List (ℕ × ℕ)) (S_zero : tape) (hS : ∃ T_rest, S_zero = 0 >> 0 >> T_rest) : ∃ cfg', ((⟨some C, ⟨1, encLeftU ((a0, z0) :: U1) L3, ([1] ^ (2 * k)) +> S_zero⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
drain_odd_to_d1
    (a0 z0 k : ℕ) (U1 L3 : List (ℕ × ℕ)) (T_rest : tape) : (⟨some C, ⟨1, encLeftU ((a0, z0) :: U1) L3, ([1] ^ (2 * k + 1)) +> (0 >> 0 >> T_rest)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some D, ⟨1, (encLeftU ((a0, z0) :: U1) L3).tail, ([1] ^ (2 * k + 4)) +> T_rest⟩⟩
cr_u_reduced_step
    (U L3 R : List (ℕ × ℕ)) (h_red : IsReducedR R) (h_ge4 : ∃ p ∈ U, p.2 ≥ 4) : (∃ cfg', ((cfg_CR_U U L3 R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone) ∨ (∃ U' R', ((cfg_CR_U U L3 R) [target_tm]⊢⁺ cfg_CR_U U' L3 R') ∧ IsReducedR R' ∧ ((remTailLen R' < remTailLen R) ∨ (remTailLen R' = remTailLen R ∧ wU U' < wU U) ∨ (remTailLen R' = remTailLen R ∧ wU U' = wU U ∧ phiU U' < phiU U) ∨ (remTailLen R' = remTailLen R ∧ wU U' = wU U ∧ phiU U' = phiU U ∧ onesU U' < onesU U)))
cr_odd_drain_exit
    (aL bL k : ℕ) (L' R_rest : List (ℕ × ℕ)) (hd1 : (⟨some C, ⟨1, encLeft ((aL, bL) :: L'), ([1] ^ (2 * k + 1)) +> (0 >> 0 >> encRight R_rest)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some D, ⟨1, (encLeft ((aL, bL) :: L')).tail, ([1] ^ (2 * k + 4)) +> encRight R_rest⟩⟩) : ∃ cfg', ((⟨some C, ⟨1, encLeft ((aL, bL) :: L'), ([1] ^ (2 * k + 1)) +> (0 >> 0 >> encRight R_rest)⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
cr_u_reduced_closed
    ∀ (t : ℕ), ∀ (w : ℕ), ∀ (p : ℕ), ∀ (o : ℕ), ∀ (U L3 R : List (ℕ × ℕ)), remTailLen R = t → wU U = w → phiU U = p → onesU U = o → IsReducedR R → (∃ q ∈ U, q.2 ≥ 4) → ∃ cfg', ((cfg_CR_U U L3 R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
cr_dge5_w0_closed
    (d' aL bL bR d2 b2 : ℕ) (L' R2 : List (ℕ × ℕ)) (hbR_0 : bR % 2 = 0) : ∃ cfg', ((cfg_CR_n_n ((aL, bL) :: L') ((d' + 5, bR) :: (d2, b2) :: R2)) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_BR_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_FR_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_FR_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_AL_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AL_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_DB_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DB_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_CR_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CR_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_FB_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_FB_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 C> 1 0 0` | 5 | 1 of 3 cells wrong, 18,714,554 times | `drain_even_halts` |
| `C> 1 0 1 0 0` | 15 | 1 of 4 cells wrong, 18,717,948 times | `drain_even_halts` |
| `C> 1 1 0 1 0 0` | 16 | 1 of 5 cells wrong, 22,454 times | `drain_even_halts` |
| `1 C> 1 1 1 0 0` | 9 | 1 of 5 cells wrong, 11,308 times | `drain_even_halts` |
| `C> 1 1 1 0 1 0 0` | 17 | 1 of 6 cells wrong, 22,443 times | `drain_even_halts` |
| `C> 1 1 0 1 0 1 0 0` | 26 | 1 of 7 cells wrong, 5,152 times; always the cell 7 to the right | `drain_even_halts` |
| `C> 1 1 0 1 1 1 0 0` | 20 | 1 of 7 cells wrong, 8,616 times; always the cell 2 to the right | `drain_even_halts` |
| `C> 1 1 1 1 0 1 0 0` | 18 | 1 of 7 cells wrong, 22,443 times | `drain_even_halts` |

64 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Sync bouncer counter.
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 1.0e20 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^4,625 steps (trusted).
