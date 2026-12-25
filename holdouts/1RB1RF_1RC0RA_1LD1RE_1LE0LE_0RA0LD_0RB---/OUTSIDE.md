# What others know about 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RBHHH.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^5.4 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---`,
> a 4-mode (`AR_n_n`, `CL_n_n`, `CL_1_n`, `FL_n_11`) asymmetric `(3, 1)`-separator zero-digit
> pair-stack (`dSym = 0, sSym = 1`) with mod-3 sweeps; E1 sibling of
> `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
step_A_nil
    (L_tail : List (ℕ × ℕ)) (U : List ℕ) : (ModeA L_tail U []) [target_tm]⊢⁺ ModeC1 L_tail U []
step_A_succ
    (L_tail : List (ℕ × ℕ)) (U : List ℕ) (d b : ℕ) (R : List (ℕ × ℕ)) : (ModeA L_tail U ((d + 1, b) :: R)) [target_tm]⊢⁺ ModeC1 L_tail U ((d, b) :: R)
step_A_00
    (L_tail : List (ℕ × ℕ)) (U : List ℕ) (b : ℕ) (hb : b % 3 = 0) (R : List (ℕ × ℕ)) : (ModeA L_tail U ((0, b) :: R)) [target_tm]⊢⁺ ModeA L_tail (1 :: U) R
step_A_01
    (L_tail : List (ℕ × ℕ)) (U : List ℕ) (b : ℕ) (hb : b % 3 = 1) (R : List (ℕ × ℕ)) : (ModeA L_tail U ((0, b) :: R)) [target_tm]⊢⁺ ModeF2 L_tail U R
step_A_02
    (L_tail : List (ℕ × ℕ)) (U : List ℕ) (b : ℕ) (hb : b % 3 = 2) (R : List (ℕ × ℕ)) : (ModeA L_tail U ((0, b) :: R)) [target_tm]⊢⁺ ModeA L_tail (3 :: U) R
step_C1_1_0
    (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeC1 L_tail (1 :: 0 :: U) R) [target_tm]⊢⁺ ModeC1 L_tail U ((1, 0) :: R)
step_C1_1_1
    (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeC1 L_tail (1 :: 1 :: U) R) [target_tm]⊢⁺ ModeE1 L_tail U ((1, 0) :: R)
step_C1_1_2
    (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeC1 L_tail (1 :: 2 :: U) R) [target_tm]⊢⁺ ModeF2 L_tail U ((1, 0) :: R)
step_C1_1_add3
    (L_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeC1 L_tail (1 :: (k + 3) :: U) R) [target_tm]⊢⁺ ModeF1 L_tail (k :: U) ((0, 0) :: (0, 0) :: R)
step_C1_2
    (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeC1 L_tail (2 :: U) R) [target_tm]⊢⁺ ModeF1 L_tail U ((0, 0) :: R)
step_C1_add3
    (L_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeC1 L_tail ((k + 3) :: U) R) [target_tm]⊢⁺ ModeE1 L_tail (k :: U) ((0, 0) :: R)
step_E1_0
    (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeE1 L_tail (0 :: U) R) [target_tm]⊢⁺ ModeC1 L_tail U ((0, 0) :: R)
step_E1_1
    (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeE1 L_tail (1 :: U) R) [target_tm]⊢⁺ ModeE1 L_tail U ((0, 0) :: R)
step_E1_2
    (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeE1 L_tail (2 :: U) R) [target_tm]⊢⁺ ModeF2 L_tail U ((0, 0) :: R)
step_E1_add3
    (L_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeE1 L_tail ((k + 3) :: U) R) [target_tm]⊢⁺ ModeA L_tail (1 :: 2 :: k :: U) R
step_F2_1
    (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeF2 L_tail (1 :: U) R) [target_tm]⊢⁺ ModeC1 L_tail U ((0, 2) :: R)
step_F2_2
    (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeF2 L_tail (2 :: U) R) [target_tm]⊢⁺ ModeE1 L_tail U ((0, 2) :: R)
step_F2_3
    (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeF2 L_tail (3 :: U) R) [target_tm]⊢⁺ ModeF2 L_tail U ((0, 2) :: R)
step_F2_add4
    (L_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeF2 L_tail ((k + 4) :: U) R) [target_tm]⊢⁺ ModeA L_tail (3 :: 2 :: k :: U) R
step_F1_1
    (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeF1 L_tail (1 :: U) R) [target_tm]⊢⁺ ModeC1 L_tail U ((0, 1) :: R)
step_F1_2
    (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeF1 L_tail (2 :: U) R) [target_tm]⊢⁺ ModeE1 L_tail U ((0, 1) :: R)
step_F1_3
    (L_tail : List (ℕ × ℕ)) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeF1 L_tail (3 :: U) R) [target_tm]⊢⁺ ModeF2 L_tail U ((0, 1) :: R)
step_F1_add4
    (L_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeF1 L_tail ((k + 4) :: U) R) [target_tm]⊢⁺ ModeE1 L_tail (k :: U) ((0, 2) :: R)
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
step_F2_0_cons
    (L_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeF2 L_tail (0 :: k :: U) R) [target_tm]⊢⁺ ModeA L_tail (2 :: (k + 1) :: U) R
step_F1_0_cons
    (L_tail : List (ℕ × ℕ)) (k : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) : (ModeF1 L_tail (0 :: k :: U) R) [target_tm]⊢⁺ ModeA L_tail ((k + 3) :: U) R
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', ((cfg) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Tracker class: Bell eats counter.
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 1.0e14 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^16.0 steps (trusted).
