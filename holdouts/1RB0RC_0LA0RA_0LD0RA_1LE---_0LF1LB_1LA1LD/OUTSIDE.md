# What others know about 1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RC_0LA0RA_0LD0RA_1LEHHH_0LF1LB_1LA1LD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RC_0LA0RA_0LD0RA_1LEHHH_0LF1LB_1LA1LD.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^2.6 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`,
> a 6-mode (`AR_n_n`, `CR_n_n`, `FL_1_n`, `AL_n_1`, `BR_1_1`, `BR_11_1`) `(2, 3)`-separator
> zero-digit pair-stack (`dSym = 0, sSym = 1`) with mod-3 rightward drain sweeps
> (`drain_br_B_t1`). Anchors its 2-machine E1 pair with
> `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack420
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack420 cfg₀
br_F1_nil
    (L R : List (ℕ × ℕ)) : (cfg_br_F1 [] L R) [target_tm]⊢⁺ cfg_BR_11_1 L ((0, 0) :: R)
br_F1_t1
    (T' : List BRTok) (L R : List (ℕ × ℕ)) : (cfg_br_F1 (.t1 :: T') L R) [target_tm]⊢⁺ cfg_br_A (.t0 :: .t0 :: T') L R
br_F1_t2
    (T' : List BRTok) (L R : List (ℕ × ℕ)) : (cfg_br_F1 (.t2 :: T') L R) [target_tm]⊢⁺ cfg_br_F T' L R
br_F1_t0_nil
    (L R : List (ℕ × ℕ)) : (cfg_br_F1 [.t0] L R) [target_tm]⊢⁺ cfg_AR_n_n (bumpHead (bumpHead (bumpHead L))) ((0, 2) :: R)
br_F1_t0_t0
    (T' : List BRTok) (L R : List (ℕ × ℕ)) : (cfg_br_F1 (.t0 :: .t0 :: T') L R) [target_tm]⊢⁺ cfg_br_D T' L ((0, 2) :: R)
br_F1_t0_t1
    (T' : List BRTok) (L R : List (ℕ × ℕ)) : (cfg_br_F1 (.t0 :: .t1 :: T') L R) [target_tm]⊢⁺ cfg_br_B T' L ((0, 2) :: R)
br_F1_t0_t2
    (T' : List BRTok) (L R : List (ℕ × ℕ)) : (cfg_br_F1 (.t0 :: .t2 :: T') L R) [target_tm]⊢⁺ cfg_br_D (.t0 :: T') L ((0, 2) :: R)
br_D_nil
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_br_D [] L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
br_D_t0
    (T' : List BRTok) (L R : List (ℕ × ℕ)) : (cfg_br_D (.t0 :: T') L R) [target_tm]⊢⁺ cfg_br_F1 T' L ((0, 0) :: R)
br_D_t1
    (T' : List BRTok) (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_br_D (.t1 :: T') L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
br_D_t2
    (T' : List BRTok) (L R : List (ℕ × ℕ)) : (cfg_br_D (.t2 :: T') L R) [target_tm]⊢⁺ cfg_br_A (.t0 :: .t1 :: T') L R
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
step_AR_empty
    (L : List (ℕ × ℕ)) : (cfg_AR_n_n L []) [target_tm]⊢⁺ cfg_CR_n_n (bumpHead L) []
step_AR_zero_s0
    (L : List (ℕ × ℕ)) (b : ℕ) (R : List (ℕ × ℕ)) (hb : b % 3 = 0) : (cfg_AR_n_n L ((0, b) :: R)) [target_tm]⊢⁺ cfg_BR_1_1 L R
step_BR_1_1_empty
    (L : List (ℕ × ℕ)) : (cfg_BR_1_1 L []) [target_tm]⊢⁺ cfg_AR_n_n ((0, 0) :: L) []
step_BR_11_1_empty
    (L : List (ℕ × ℕ)) : (cfg_BR_11_1 L []) [target_tm]⊢⁺ cfg_AR_n_n ((0, 1) :: L) []
drain_AR_zero_s0
    (k : ℕ) : ∀ (L : List (ℕ × ℕ)), (cfg_AR_n_n L (push00_420 (k + 1) [])) [target_tm]⊢⁺ cfg_AR_n_n (push00_420 (k + 1) L) []
step_FL1_one_s0
    (L R : List (ℕ × ℕ)) : (cfg_FL_1_n ((1, 0) :: L) R) [target_tm]⊢⁺ cfg_FL_1_n L ((0, 1) :: R)
drain_FL1_ones
    (k : ℕ) : ∀ (L R : List (ℕ × ℕ)), (cfg_FL_1_n (push10_420 (k + 1) L) R) [target_tm]⊢⁺ cfg_FL_1_n L (push01_420 (k + 1) R)
step_br_B_t1
    (T : List BRTok) (L R : List (ℕ × ℕ)) : (cfg_br_B (.t1 :: T) L R) [target_tm]⊢⁺ cfg_br_B T L ((0, 1) :: R)
drain_br_B_t1
    (k : ℕ) : ∀ (T : List BRTok) (L R : List (ℕ × ℕ)), (cfg_br_B (pushTok1_420 (k + 1) T) L R) [target_tm]⊢⁺ cfg_br_B T L (push01_420 (k + 1) R)
mode_BR_1_1_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR_1_1 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_BR_11_1_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR_11_1 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
step_AR_succ
    (L : List (ℕ × ℕ)) (a b : ℕ) (R : List (ℕ × ℕ)) : (cfg_AR_n_n L ((a + 1, b) :: R)) [target_tm]⊢⁺ cfg_CR_n_n (bumpHead L) ((a, b % 3) :: R)
step_AR_zero_s1
    (L : List (ℕ × ℕ)) (b : ℕ) (R : List (ℕ × ℕ)) (hb : b % 3 = 1) : (cfg_AR_n_n L ((0, b) :: R)) [target_tm]⊢⁺ cfg_CR_n_n ((1, 0) :: L) (normHead3_420 R)
step_AR_zero_s2
    (L : List (ℕ × ℕ)) (b : ℕ) (R : List (ℕ × ℕ)) (hb : b % 3 = 2) : (cfg_AR_n_n L ((0, b) :: R)) [target_tm]⊢⁺ cfg_AR_n_n ((2, 0) :: L) (normHead3_420 R)
mode_AR_n_n_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AR_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AL_n_1_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hL : SafeAL1_420 L) : ∃ cfg', ((cfg_AL_n_1 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_FL_1_n_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hL : SafeFL1_420 L) : ∃ cfg', ((cfg_FL_1_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_FL_1_n_empty_turnaround
    (R : List (ℕ × ℕ)) : (cfg_FL_1_n [] R) [target_tm]⊢⁺ cfg_AR_n_n [] ((0, 0) :: (0, 1) :: R)
mode_AL_n_1_empty_turnaround
    (R : List (ℕ × ℕ)) : (cfg_AL_n_1 [] R) [target_tm]⊢⁺ cfg_AR_n_n [(0, 0)] (normHead3_420 R)
mode_FL_1_n_halt
    (b2 : ℕ) (L3 R : List (ℕ × ℕ)) (hb : b2 % 2 = 1) : ∃ cfg', ((cfg_FL_1_n ((1, b2) :: L3) R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_CR_n_n_empty_halt
    (b9 : ℕ) (L10 : List (ℕ × ℕ)) (hb : b9 % 2 = 1) : ∃ cfg', ((cfg_CR_n_n ((1, b9) :: L10) []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_AR_empty_preimage_halt
    (b : ℕ) (L' : List (ℕ × ℕ)) (hb : b % 2 = 1) : ∃ cfg', ((cfg_AR_n_n ((0, b) :: L') []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_BR_111_1_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR_111_1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_AR_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AR_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_CR_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CR_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_FL_1_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_FL_1_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_AL_n_1_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AL_n_1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_BR_1_1_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR_1_1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_BR_11_1_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR_11_1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
step_BR_1_1_cons
    (L : List (ℕ × ℕ)) (a b : ℕ) (R : List (ℕ × ℕ)) : (cfg_BR_1_1 L ((a, b) :: R)) [target_tm]⊢⁺ cfg_AR_n_n ((0, 0) :: L) ((a, b % 3) :: R)
step_BR_11_1_cons
    (L : List (ℕ × ℕ)) (a b : ℕ) (R : List (ℕ × ℕ)) : (cfg_BR_11_1 L ((a, b) :: R)) [target_tm]⊢⁺ cfg_AR_n_n ((0, 1) :: L) ((a, b % 3) :: R)
validStack420_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack420 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack420 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 1 0 A> 0 0` | 7 | 1 of 4 cells wrong, 6,951 times | `mode_AR_empty_preimage_halt` |
| `1 1 0 0 C> 0` | 4 | 1 of 4 cells wrong, 21,425,216 times; always the cell 4 to the left | `mode_CR_n_n_empty_halt` |
| `1 1 0 0 F> 1` | 4 | 1 of 4 cells wrong, 13,539,868 times | `mode_FL_1_n_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "The Pascal bulk never sends 303 copy bits in a row": already in our reduction. Their shapes are the words our zone automaton stops on. The open part is how many copy bits the bulk sends in a row, and no shape speaks about that.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 13620](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L13620): proved to halt together with `1LB---_0LC1LE_1LD1LA_1RE0RF_0LD0RD_0LA0RD`
- [verify/Eqv_v3.v, line 909](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L909): proved to halt together with `1LB0LB_0RC0LA_1RE1LD_0RA---_0RF1RB_1RA1RC`

## Wiki and community tracker

- Tracker class: Chaotic 1dCA-like in bouncer.
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 7.2e12 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^10.7 steps (trusted).
