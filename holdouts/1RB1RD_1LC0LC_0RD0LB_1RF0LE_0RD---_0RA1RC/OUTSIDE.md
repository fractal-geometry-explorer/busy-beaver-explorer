# What others know about 1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RDHHH_0RA1RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RDHHH_0RA1RC.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^2.4 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC`,
> an asymmetric `(3, 2)`-separator zero-digit pair-stack (`dSym = 0, sSym = 1`), mirrored
> E1 sibling of `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack769
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack769 cfg₀
cl_A1_nil
    (L R : List (ℕ × ℕ)) : (cfg_cl_A1 [] L R) [target_tm]⊢⁺ cfg_CL_1_11 ((0, 0) :: L) R
cl_A1_t1
    (T' : List BRTok) (L R : List (ℕ × ℕ)) : (cfg_cl_A1 (.t1 :: T') L R) [target_tm]⊢⁺ cfg_cl_B (.t0 :: .t0 :: T') L R
cl_A1_t2
    (T' : List BRTok) (L R : List (ℕ × ℕ)) : (cfg_cl_A1 (.t2 :: T') L R) [target_tm]⊢⁺ cfg_cl_A T' L R
cl_A1_t0_nil
    (L R : List (ℕ × ℕ)) : (cfg_cl_A1 [.t0] L R) [target_tm]⊢⁺ cfg_BL_n_n ((0, 2) :: L) (bumpHead (bumpHead (bumpHead R)))
cl_A1_t0_t0
    (T' : List BRTok) (L R : List (ℕ × ℕ)) : (cfg_cl_A1 (.t0 :: .t0 :: T') L R) [target_tm]⊢⁺ cfg_cl_D T' ((0, 2) :: L) R
cl_A1_t0_t1
    (T' : List BRTok) (L R : List (ℕ × ℕ)) : (cfg_cl_A1 (.t0 :: .t1 :: T') L R) [target_tm]⊢⁺ cfg_cl_C T' ((0, 2) :: L) R
cl_A1_t0_t2
    (T' : List BRTok) (L R : List (ℕ × ℕ)) : (cfg_cl_A1 (.t0 :: .t2 :: T') L R) [target_tm]⊢⁺ cfg_cl_D (.t0 :: T') ((0, 2) :: L) R
cl_D_nil
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_cl_D [] L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
cl_D_t0
    (T' : List BRTok) (L R : List (ℕ × ℕ)) : (cfg_cl_D (.t0 :: T') L R) [target_tm]⊢⁺ cfg_cl_A1 T' ((0, 0) :: L) R
cl_D_t1
    (T' : List BRTok) (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_cl_D (.t1 :: T') L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
cl_D_t2
    (T' : List BRTok) (L R : List (ℕ × ℕ)) : (cfg_cl_D (.t2 :: T') L R) [target_tm]⊢⁺ cfg_cl_B (.t0 :: .t1 :: T') L R
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
step_BL_empty
    (R : List (ℕ × ℕ)) : (cfg_BL_n_n [] R) [target_tm]⊢⁺ cfg_DR_n_n [] (bumpHead R)
step_BL_zero_s0
    (b : ℕ) (L R : List (ℕ × ℕ)) (hb : b % 3 = 0) : (cfg_BL_n_n ((0, b) :: L) R) [target_tm]⊢⁺ cfg_CL_1_1 L R
step_CL_1_1_empty
    (R : List (ℕ × ℕ)) : (cfg_CL_1_1 [] R) [target_tm]⊢⁺ cfg_BL_n_n [] ((0, 0) :: R)
step_CL_1_11_empty
    (R : List (ℕ × ℕ)) : (cfg_CL_1_11 [] R) [target_tm]⊢⁺ cfg_BL_n_n [] ((0, 1) :: R)
drain_BL_zero_s0
    (k : ℕ) : ∀ (R : List (ℕ × ℕ)), (cfg_BL_n_n (push00_769 (k + 1) []) R) [target_tm]⊢⁺ cfg_BL_n_n [] (push00_769 (k + 1) R)
step_AR1_one_s0
    (L R : List (ℕ × ℕ)) : (cfg_AR_n_1 L ((1, 0) :: R)) [target_tm]⊢⁺ cfg_AR_n_1 ((0, 1) :: L) R
drain_AR1_ones
    (k : ℕ) : ∀ (L R : List (ℕ × ℕ)), (cfg_AR_n_1 L (push10_769 (k + 1) R)) [target_tm]⊢⁺ cfg_AR_n_1 (push01_769 (k + 1) L) R
step_cl_C_t1
    (T : List BRTok) (L R : List (ℕ × ℕ)) : (cfg_cl_C (.t1 :: T) L R) [target_tm]⊢⁺ cfg_cl_C T ((0, 1) :: L) R
drain_cl_C_t1
    (k : ℕ) : ∀ (T : List BRTok) (L R : List (ℕ × ℕ)), (cfg_cl_C (pushTok1_769 (k + 1) T) L R) [target_tm]⊢⁺ cfg_cl_C T (push01_769 (k + 1) L) R
mode_CL_1_1_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CL_1_1 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_CL_1_11_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CL_1_11 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
step_BL_succ
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_BL_n_n ((a + 1, b) :: L) R) [target_tm]⊢⁺ cfg_DR_n_n ((a, b % 3) :: L) (bumpHead R)
step_BL_zero_s1
    (b : ℕ) (L R : List (ℕ × ℕ)) (hb : b % 3 = 1) : (cfg_BL_n_n ((0, b) :: L) R) [target_tm]⊢⁺ cfg_DR_n_n (normHead3_769 L) ((1, 0) :: R)
step_BL_zero_s2
    (b : ℕ) (L R : List (ℕ × ℕ)) (hb : b % 3 = 2) : (cfg_BL_n_n ((0, b) :: L) R) [target_tm]⊢⁺ cfg_BL_n_n (normHead3_769 L) ((2, 0) :: R)
mode_BL_n_n_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BL_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_BR_1_n_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hR : SafeBR1_769 R) : ∃ cfg', ((cfg_BR_1_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AR_n_1_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hR : SafeAR1_769 R) : ∃ cfg', ((cfg_AR_n_1 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AR_n_1_empty_turnaround
    (L : List (ℕ × ℕ)) : (cfg_AR_n_1 L []) [target_tm]⊢⁺ cfg_BL_n_n ((0, 0) :: (0, 1) :: L) []
mode_BR_1_n_empty_turnaround
    (L : List (ℕ × ℕ)) : (cfg_BR_1_n L []) [target_tm]⊢⁺ cfg_BL_n_n (normHead3_769 L) [(0, 0)]
mode_AR_n_1_halt
    (b2 : ℕ) (L R3 : List (ℕ × ℕ)) (hb : b2 % 2 = 1) : ∃ cfg', ((cfg_AR_n_1 L ((1, b2) :: R3)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_DR_n_n_halt
    (b2 : ℕ) (L R3 : List (ℕ × ℕ)) (hb : b2 % 2 = 1) : ∃ cfg', ((cfg_DR_n_n L ((1, b2) :: R3)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_BL_empty_preimage_halt
    (b : ℕ) (R' : List (ℕ × ℕ)) (hb : b % 2 = 1) : ∃ cfg', ((cfg_BL_n_n [] ((0, b) :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_CL_1_111_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CL_1_111 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_BL_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BL_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_DR_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DR_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_AR_n_1_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AR_n_1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_BR_1_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR_1_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_CL_1_1_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CL_1_1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_CL_1_11_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CL_1_11 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
step_CL_1_1_cons
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_CL_1_1 ((a, b) :: L) R) [target_tm]⊢⁺ cfg_BL_n_n ((a, b % 3) :: L) ((0, 0) :: R)
step_CL_1_11_cons
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_CL_1_11 ((a, b) :: L) R) [target_tm]⊢⁺ cfg_BL_n_n ((a, b % 3) :: L) ((0, 1) :: R)
validStack769_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack769 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack769 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `D> 0 0 1 1` | 4 | 1 of 3 cells wrong, 34,914,314 times | `mode_DR_n_n_halt` |
| `A> 1 0 0 1 1` | 5 | 1 of 4 cells wrong, 13,488,498 times | `mode_AR_n_1_halt` |
| `0 B> 0 0 1 1` | 8 | 1 of 4 cells wrong, 5,023 times | `mode_BL_empty_preimage_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "The Pascal bulk never sends 303 copy bits in a row": already in our reduction. Their shapes are the words our zone automaton stops on. The open part is how many copy bits the bulk sends in a row, and no shape speaks about that.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/Eqv_v3.v, line 3231](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L3231): proved to halt together with `1RB1RF_1LC0LC_0RD0LB_1RE1RE_0RA1RC_1RE---`

## Wiki and community tracker

- Tracker class: Chaotic 1dCA-like in bouncer.
- Newer tracker: A bit-level cellular automaton with a controller: one sweep sends a word to its running XOR with an alternating bit. Exact on every round checked, not proved.
- Tracker: simulated to: 7.9e12 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^10.7 steps (trusted).
