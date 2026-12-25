# What others know about 1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RFHHH_1LA0LB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RFHHH_1LA0LB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^3,303 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB`,
> a 3-mode (`AL`, `BR`, `DR`) asymmetric `(2, 1)`-separator pair-stack (`dSym = 1, sSym = 0`)
> with inductive multi-block walk contractions (`walkL_AL_zeros`, `walkR_DR_zeros`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack394
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack394 cfg₀
step_AL_zero_zero
    (L R : List (ℕ × ℕ)) : (cfg_AL ((0, 0) :: L) R) [target_tm]⊢⁺ cfg_AL L ((0, 0) :: R)
walkL_AL_zeros
    (k : ℕ) (L R : List (ℕ × ℕ)) : (cfg_AL (pushZeros (k + 1) L) R) [target_tm]⊢⁺ cfg_AL L (pushZeros (k + 1) R)
step_DR_zero_zero
    (L R : List (ℕ × ℕ)) : (cfg_DR L ((0, 0) :: (0, 0) :: R)) [target_tm]⊢⁺ cfg_DR ((0, 0) :: L) ((0, 0) :: R)
walkR_DR_zeros
    (k : ℕ) (L R : List (ℕ × ℕ)) : (cfg_DR L (pushZeros (k + 1) ((0, 0) :: R))) [target_tm]⊢⁺ cfg_DR (pushZeros (k + 1) L) ((0, 0) :: R)
cr_clean_closes
    (b0 : ℕ) (L_tail R_bot : List (ℕ × ℕ)) : ∃ cfg', ((evalLocalCfg .CR ((0, b0) :: L_tail) [] R_bot) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
local_P_run
    (m : LocalMode) (L P R_bot : List (ℕ × ℕ)) (hv : ValidP m L P) : ∃ cfg', ((evalLocalCfg m L P R_bot) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
step_AL_one_s0
    (L R : List (ℕ × ℕ)) : (cfg_AL ((1, 0) :: L) R) [target_tm]⊢⁺ cfg_AL ((0, 0) :: L) (bumpHead R)
step_AL_one_s0_sweep
    (L R : List (ℕ × ℕ)) : (cfg_AL ((1, 0) :: L) R) [target_tm]⊢⁺ cfg_AL L ((0, 0) :: bumpHead R)
drain_AL_ones_s0
    (k : ℕ) : ∀ (L R : List (ℕ × ℕ)), (cfg_AL (push10_394 (k + 1) L) R) [target_tm]⊢⁺ cfg_AL L (iterBump00_394 (k + 1) R)
step_BR_double_zero
    (L R : List (ℕ × ℕ)) : (cfg_BR L ((0, 0) :: (0, 0) :: R)) [target_tm]⊢⁺ cfg_BR ((0, 0) :: bumpHead (bumpHead L)) R
drain_BR_double_zeros
    (k : ℕ) : ∀ (L R : List (ℕ × ℕ)), (cfg_BR L (pushZeros (2 * (k + 1)) R)) [target_tm]⊢⁺ cfg_BR (iterBump2_394 (k + 1) L) R
mode_AL_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AL L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_BR_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hR : SafeBR394 R) : ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_DR_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hR : SafeDR394 R) : ∃ cfg', ((cfg_DR L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_DR_empty_turnaround
    (L : List (ℕ × ℕ)) : (cfg_DR L []) [target_tm]⊢⁺ cfg_AL ((0, 0) :: L) [(0, 0)]
mode_BR_empty_turnaround
    (L : List (ℕ × ℕ)) : (cfg_BR L []) [target_tm]⊢⁺ cfg_AL ((0, 0) :: L) [(0, 0)]
mode_DR_halt
    (L : List (ℕ × ℕ)) (d1' c1 : ℕ) (R' : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DR L ((d1' + 1, c1) :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_BR_succ_succ_halt
    (L : List (ℕ × ℕ)) (d1' c1 : ℕ) (R' : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR L ((d1' + 2, c1) :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
mode_AL_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AL L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_BR_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_DR_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DR L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
validStack394_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack394 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack394 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `D> 1 1` | 1 | 1 of 1 cells wrong, 37,476,643 times | `mode_DR_halt` |
| `B> 1 1 1` | 2 | 1 of 2 cells wrong, 36,911 times | `mode_BR_succ_succ_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/RWLAccHaltv6.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWLAccHaltv6.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Chaotic Bell Class 2.
- Newer tracker: One table with 57 to 65 segments on the tape.
- Tracker: simulated to: 1.0e80 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^14.1 steps (trusted).
- DeepMind states a deeper reach (10^3,303).
