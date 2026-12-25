# What others know about 1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RE_0LC1RF_HHH1LD_1LE0LD_1LA1LB_1RF0RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RE_0LC1RF_HHH1LD_1LE0LD_1LA1LB_1RF0RA.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^11.8 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA`,
> a 6-mode asymmetric `(3, 2)`-separator zero-digit pair-stack (`dSym = 0, sSym = 1`)
> with stride-3 left digits; mirrored E1 twin of
> `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ((init []) [target_tm]⊢⁺ evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack706
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack706 cfg₀
step_AR0_0
    (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (ModeAR0 L (.t0 :: U) R) [target_tm]⊢⁺ ModeAR0 ((0, 1) :: L) U R
step_AR0_1
    (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (ModeAR0 L (.t1 :: U) R) [target_tm]⊢⁺ ModeAR1 ((0, 1) :: L) U R
step_AR0_2
    (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (ModeAR0 L (.t2 :: U) R) [target_tm]⊢⁺ ModeAR1 ((0, 2) :: L) U R
step_AR0_3
    (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (ModeAR0 L (.t3 :: U) R) [target_tm]⊢⁺ ModeAR0 ((0, 0) :: (0, 2) :: L) U R
step_AR0_4
    (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (ModeAR0 L (.t4 :: U) R) [target_tm]⊢⁺ ModeDL true false L (.t2 :: U) R
step_AR0_5
    (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (ModeAR0 L (.t5 :: U) R) [target_tm]⊢⁺ ModeDL true false L (.t3 :: U) R
step_AR1_0
    (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (ModeAR1 L (.t0 :: U) R) [target_tm]⊢⁺ ModeAR0 ((0, 0) :: (0, 0) :: L) U R
step_AR1_1
    (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (ModeAR1 L (.t1 :: U) R) [target_tm]⊢⁺ ModeAR1 ((0, 0) :: (0, 0) :: L) U R
step_AR1_2
    (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (ModeAR1 L (.t2 :: U) R) [target_tm]⊢⁺ ModeAR1 ((0, 0) :: L) (.t0 :: U) R
step_AR1_3
    (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (ModeAR1 L (.t3 :: U) R) [target_tm]⊢⁺ ModeAR1 ((0, 0) :: L) (.t1 :: U) R
step_AR1_4
    (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (ModeAR1 L (.t4 :: U) R) [target_tm]⊢⁺ ModeAR0 ((0, 0) :: L) (.t2 :: U) R
step_AR1_5
    (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (ModeAR1 L (.t5 :: U) R) [target_tm]⊢⁺ ModeAR0 ((0, 0) :: L) (.t3 :: U) R
step_DL_nil
    (dl : Bool) (U : List Tok) (R : List (ℕ × ℕ)) : (cfgDL dl [] U R) [target_tm]⊢⁺ ModeAR dl [(0, 1)] U R
step_DL_succ
    (dl : Bool) (a b : ℕ) (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (cfgDL dl ((a + 1, b) :: L) U R) [target_tm]⊢⁺ ModeAR dl ((0, 1) :: (a, b) :: L) U R
step_DL0_01
    (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (cfgDL false ((0, 1) :: L) U R) [target_tm]⊢⁺ ModeAR1 ((0, 0) :: L) U R
step_DL1_01
    (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (cfgDL true ((0, 1) :: L) U R) [target_tm]⊢⁺ ModeAR0 ((0, 0) :: (0, 0) :: L) U R
step_DL0_02
    (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (cfgDL false ((0, 2) :: L) U R) [target_tm]⊢⁺ ModeAR1 ((0, 1) :: L) U R
step_DL1_02
    (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (cfgDL true ((0, 2) :: L) U R) [target_tm]⊢⁺ ModeAR0 ((0, 0) :: (0, 1) :: L) U R
step_DL_00_00
    (dl : Bool) (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (cfgDL dl ((0, 0) :: (0, 0) :: L) U R) [target_tm]⊢⁺ ModeDL true false L (tok01 dl :: U) R
step_DL_00_01
    (dl : Bool) (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (cfgDL dl ((0, 0) :: (0, 1) :: L) U R) [target_tm]⊢⁺ ModeDL false false L (tok23 dl :: U) R
step_DL_00_02
    (dl : Bool) (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)) : (cfgDL dl ((0, 0) :: (0, 2) :: L) U R) [target_tm]⊢⁺ ModeDL false false L (tok45 dl :: U) R
step_00_false
    {c₀ : Cfg (Fin 2) (Fin 6)} {dl : Bool} {L R : List (ℕ × ℕ)} {r : List Tok} {W C Emax : ℕ} (hstep : (c₀) [target_tm]⊢⁺ ModeDL dl false ((0, 0) :: L) r R) (hg : GoodExit dl false r W C Emax) : ((c₀) [target_tm]⊢⁺ ModeDL dl true L r R) ∧ GoodExit dl true r (W + 2) (C + 2) (Emax + 2) ∧ bval dl + 2 * bval true + sumEU r = (bval dl + 2 * bval false + sumEU r) + 2
step_00_true
    {c₀ : Cfg (Fin 2) (Fin 6)} {dl : Bool} {L R : List (ℕ × ℕ)} {r : List Tok} {W C Emax : ℕ} (hstep : (c₀) [target_tm]⊢⁺ ModeDL dl true ((0, 0) :: L) r R) (hg : GoodExit dl true r W C Emax) : ((c₀) [target_tm]⊢⁺ ModeDL true false L (tok01 dl :: r) R) ∧ GoodExit true false (tok01 dl :: r) (W + 2) (C + 2) (Emax - 1) ∧ (bval true + 2 * bval false + sumEU (tok01 dl :: r)) + 1 = bval dl + 2 * bval true + sumEU r
AR_n_n_drain_00_steps
    (k : ℕ) : ∀ (L R : List (ℕ × ℕ)), (cfg_AR_n_n L (List.replicate k (0, 0) ++ R)) [target_tm]⊢* cfg_AR_n_n (List.replicate k (0, 1) ++ L) R
AR_n_1_drain_01_steps
    (k : ℕ) : ∀ (L R : List (ℕ × ℕ)), (cfg_AR_n_1 L (List.replicate k (0, 1) ++ R)) [target_tm]⊢* cfg_AR_n_1 (List.replicate (2 * k) (0, 0) ++ L) R
ModeAR0_drain_t0_steps
    (k : ℕ) : ∀ (L : List (ℕ × ℕ)) (U : List Tok) (R : List (ℕ × ℕ)), (ModeAR0 L (List.replicate k .t0 ++ U) R) [target_tm]⊢* ModeAR0 (List.replicate k (0, 1) ++ L) U R
mode_AR_n_11_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .AR_n_11 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AR_n_n_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .AR_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AR_n_1_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .AR_n_1 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_DL_n_n_nil_nonhalting
    (R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .DL_n_n [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_DL_n_1_nil_nonhalting
    (R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .DL_n_1 [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
step_empty_to_validStack706
    (m : StackMode) : ∃ cfg', ((evalStackCfg m [] []) [target_tm]⊢⁺ cfg') ∧ ValidStack706 cfg'
mode_DL_n_n_sep1_nonhalting
    (L' R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .DL_n_n ((0, 1) :: L') R) [target_tm]⊢⁺ cfg') ∧ ValidStack706 cfg'
mode_DL_n_n_sep2_nonhalting
    (L' R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .DL_n_n ((0, 2) :: L') R) [target_tm]⊢⁺ cfg') ∧ ValidStack706 cfg'
mode_DL_n_1_sep1_nonhalting
    (L' R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .DL_n_1 ((0, 1) :: L') R) [target_tm]⊢⁺ cfg') ∧ ValidStack706 cfg'
mode_DL_n_1_sep2_nonhalting
    (L' R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .DL_n_1 ((0, 2) :: L') R) [target_tm]⊢⁺ cfg') ∧ ValidStack706 cfg'
mode_DL_n_n_succ_nonhalting
    (a b : ℕ) (L' R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .DL_n_n ((a + 1, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ ValidStack706 cfg'
mode_DL_n_1_succ_nonhalting
    (a b : ℕ) (L' R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .DL_n_1 ((a + 1, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ ValidStack706 cfg'
mode_DL_n_n_pair_00_00_nil_nonhalting
    (R : List (ℕ × ℕ)) : ((evalStackCfg .DL_n_n [(0, 0), (0, 0)] R) [target_tm]⊢⁺ evalStackCfg .AR_n_n [(0, 0), (0, 0), (0, 1)] R) ∧ ValidStack706 (evalStackCfg .AR_n_n [(0, 0), (0, 0), (0, 1)] R)
mode_DL_n_1_pair_00_00_nil_nonhalting
    (R : List (ℕ × ℕ)) : ((evalStackCfg .DL_n_1 [(0, 0), (0, 0)] R) [target_tm]⊢⁺ evalStackCfg .AR_n_1 [(0, 0), (0, 0), (0, 1)] R) ∧ ValidStack706 (evalStackCfg .AR_n_1 [(0, 0), (0, 0), (0, 1)] R)
counterexample_validStack706_AR_n_n_00_nil_halts
    ValidStack706 (evalStackCfg .AR_n_n [(0, 0)] []) ∧ AllZeroFirstL [(0, 0)] ∧ ∃ c, ((evalStackCfg .AR_n_n [(0, 0)] []) [target_tm]⊢⁺ c) ∧ (step target_tm c).isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ((evalStackCfg m (x :: z :: L) R) [target_tm]⊢⁺ evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ((evalStackCfg m L (x :: z :: R)) [target_tm]⊢⁺ evalStackCfg m' (f L) (g z :: R)))
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', ((cfg) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
validStack706_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack706 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack706 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 1 0 A> 0 0` | 6 | 1 of 5 cells wrong, 46,705 times | `counterexample_validStack706_AR_n_n_00_nil_halts` |

- Not shown to be complete: there may be other ways to halt.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_RegularPairs.v, line 238](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_RegularPairs.v#L238): `guarded:  c0 -[tm]->* (F,(l,0,r)) -> exists t,r=[1]*>t`

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: One table, two starts: a recursive staircase list with a known grammar. Halting reduces exactly to an end-level counter.
- Tracker: simulated to: 1.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^16.0 steps (trusted).
