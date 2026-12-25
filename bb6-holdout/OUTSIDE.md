# What others know about 1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RE_1LC0RA_1LA1LD_1LAHHH_0RF0LB_0LD1RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RE_1LC0RA_1LA1LD_1LAHHH_0RF0LB_0LD1RE.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^9.2 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE`,
> an asymmetric `(4, 1)`-separator pair-stack (`dSym = 1, sSym = 0`), mirrored E1 sibling
> of `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` and
> `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack588
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack588 cfg₀
step_AL_nil_1
    (K1 : List ℕ) (R : List (ℕ × ℕ)) : (tok_cfg .AL (1 :: K1) R []) [target_tm]⊢⁺ tok_cfg .ER K1 R [(0, 0)]
step_AL_nil_2
    (K1 : List ℕ) (R : List (ℕ × ℕ)) : (tok_cfg .AL (2 :: K1) R []) [target_tm]⊢⁺ tok_cfg .BR0 K1 R [(0, 0), (0, 0), (0, 0)]
step_AL_nil_ge3
    (kpp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) : (tok_cfg .AL ((kpp + 3) :: K1) R []) [target_tm]⊢⁺ tok_cfg .ER (1 :: (kpp + 1) :: K1) R [(0, 0)]
step_AL_0_0
    (kp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) (b : ℕ) (Lp : List (ℕ × ℕ)) (hb : b % 4 = 0) : (tok_cfg .AL ((kp + 1) :: K1) R ((0, b) :: Lp)) [target_tm]⊢⁺ tok_cfg .AL (1 :: (kp + 1) :: K1) R Lp
step_AL_0_1
    (kp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) (b : ℕ) (Lp : List (ℕ × ℕ)) (hb : b % 4 = 1) : (tok_cfg .AL ((kp + 1) :: K1) R ((0, b) :: Lp)) [target_tm]⊢⁺ tok_cfg .ER ((kp + 1) :: K1) R (bumpHead Lp)
step_AL_0_2
    (kp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) (b : ℕ) (Lp : List (ℕ × ℕ)) (hb : b % 4 = 2) : (tok_cfg .AL ((kp + 1) :: K1) R ((0, b) :: Lp)) [target_tm]⊢⁺ tok_cfg .ER ((kp + 1) :: K1) R ((0, 0) :: Lp)
step_AL_0_3
    (kp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) (b : ℕ) (Lp : List (ℕ × ℕ)) (hb : b % 4 = 3) : (tok_cfg .AL ((kp + 1) :: K1) R ((0, b) :: Lp)) [target_tm]⊢⁺ tok_cfg .ER ((kp + 1) :: K1) R ((0, 1) :: Lp)
step_AL_1_0
    (kp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) (b : ℕ) (Lp : List (ℕ × ℕ)) (hb : b % 4 = 0) : (tok_cfg .AL ((kp + 1) :: K1) R ((1, b) :: Lp)) [target_tm]⊢⁺ tok_cfg .AL (2 :: (kp + 1) :: K1) R Lp
step_AL_1_1
    (kp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) (b : ℕ) (Lp : List (ℕ × ℕ)) (hb : b % 4 = 1) : (tok_cfg .AL ((kp + 1) :: K1) R ((1, b) :: Lp)) [target_tm]⊢⁺ tok_cfg .AL (1 :: 0 :: (kp + 1) :: K1) R (bumpHead Lp)
step_AL_1_2
    (kp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) (b : ℕ) (Lp : List (ℕ × ℕ)) (hb : b % 4 = 2) : (tok_cfg .AL ((kp + 1) :: K1) R ((1, b) :: Lp)) [target_tm]⊢⁺ tok_cfg .AL (1 :: 1 :: 0 :: (kp + 1) :: K1) R Lp
step_AL_1_3
    (kp : ℕ) (K1 : List ℕ) (R : List (ℕ × ℕ)) (b : ℕ) (Lp : List (ℕ × ℕ)) (hb : b % 4 = 3) : (tok_cfg .AL ((kp + 1) :: K1) R ((1, b) :: Lp)) [target_tm]⊢⁺ tok_cfg .BR0 ((kp + 1) :: K1) R ((0, 0) :: (0, 0) :: bumpHead Lp)
step_ER_0
    (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .ER (0 :: K1) R L) [target_tm]⊢⁺ tok_cfg .BR0 K1 R ((0, 0) :: L)
step_ER_1
    (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .ER (1 :: K1) R L) [target_tm]⊢⁺ tok_cfg .ER0_2 K1 R L
step_ER_2
    (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .ER (2 :: K1) R L) [target_tm]⊢⁺ tok_cfg .ER0_2 K1 R (bumpHead L)
step_ER_3
    (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .ER (3 :: K1) R L) [target_tm]⊢⁺ tok_cfg .BR0 K1 R ((0, 3) :: L)
step_ER_4
    (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .ER (4 :: K1) R L) [target_tm]⊢⁺ tok_cfg .ER K1 R ((0, 3) :: L)
step_ER_ge5
    (kp : ℕ) (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .ER ((kp + 5) :: K1) R L) [target_tm]⊢⁺ tok_cfg .AL (1 :: kp :: K1) R ((0, 3) :: L)
step_ER0_2_0
    (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .ER0_2 (0 :: K1) R L) [target_tm]⊢⁺ tok_cfg .BR0 K1 R ((0, 0) :: (0, 0) :: L)
step_ER0_2_1
    (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .ER0_2 (1 :: K1) R L) [target_tm]⊢⁺ tok_cfg .ER0_0 K1 R ((0, 2) :: L)
step_ER0_2_2
    (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .ER0_2 (2 :: K1) R L) [target_tm]⊢⁺ tok_cfg .AL (1 :: 1 :: 0 :: 1 :: K1) R L
step_ER0_2_3
    (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .ER0_2 (3 :: K1) R L) [target_tm]⊢⁺ tok_cfg .BR0 K1 R ((0, 1) :: (0, 2) :: L)
step_ER0_2_4
    (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .ER0_2 (4 :: K1) R L) [target_tm]⊢⁺ tok_cfg .ER K1 R ((0, 1) :: (0, 2) :: L)
step_ER0_2_ge5
    (kp : ℕ) (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .ER0_2 ((kp + 5) :: K1) R L) [target_tm]⊢⁺ tok_cfg .AL (1 :: kp :: K1) R ((0, 1) :: (0, 2) :: L)
step_ER0_0_0
    (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .ER0_0 (0 :: K1) R L) [target_tm]⊢⁺ tok_cfg .AL (1 :: 0 :: K1) R L
step_ER0_0_1
    (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .ER0_0 (1 :: K1) R L) [target_tm]⊢⁺ tok_cfg .ER0_0 K1 R ((0, 0) :: L)
step_ER0_0_2
    (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .ER0_0 (2 :: K1) R L) [target_tm]⊢⁺ tok_cfg .AL (2 :: 1 :: K1) R L
step_ER0_0_3
    (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .ER0_0 (3 :: K1) R L) [target_tm]⊢⁺ tok_cfg .BR0 K1 R ((0, 1) :: (0, 0) :: L)
step_ER0_0_4
    (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .ER0_0 (4 :: K1) R L) [target_tm]⊢⁺ tok_cfg .ER K1 R ((0, 1) :: (0, 0) :: L)
step_ER0_0_ge5
    (kp : ℕ) (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .ER0_0 ((kp + 5) :: K1) R L) [target_tm]⊢⁺ tok_cfg .AL (1 :: kp :: K1) R ((0, 1) :: (0, 0) :: L)
step_BR0_single_0
    (R L : List (ℕ × ℕ)) : (tok_cfg .BR0 [0] R L) [target_tm]⊢⁺ cfg_CL_n_n ((0, 0) :: L) (bumpHead R)
step_BR0_0_k2
    (k2 : ℕ) (K2 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .BR0 (0 :: k2 :: K2) R L) [target_tm]⊢⁺ tok_cfg .AL ((k2 + 2) :: K2) R L
step_BR0_1
    (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .BR0 (1 :: K1) R L) [target_tm]⊢⁺ tok_cfg .BR0 K1 R ((0, 0) :: L)
step_BR0_2
    (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .BR0 (2 :: K1) R L) [target_tm]⊢⁺ tok_cfg .ER K1 R ((0, 0) :: L)
step_BR0_ge3
    (kp : ℕ) (K1 : List ℕ) (R L : List (ℕ × ℕ)) : (tok_cfg .BR0 ((kp + 3) :: K1) R L) [target_tm]⊢⁺ tok_cfg .AL (1 :: 1 :: kp :: K1) R L
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
mode_ER_00_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_ER_00_0 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_ER_n_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_ER_n_0 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_BR_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hsafe : SafeBR R) : ∃ cfg', ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_CL_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hsafe : SafeCL L) : ∃ cfg', ((cfg_CL_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
turnaround_CL_nil_L
    (R : List (ℕ × ℕ)) : (cfg_CL_n_n [] R) [target_tm]⊢⁺ cfg_AL_n_n [] (bumpHead R)
turnaround_BR_nil_R
    (L : List (ℕ × ℕ)) : (cfg_BR_n_n L []) [target_tm]⊢⁺ cfg_CL_n_n L [(0, 0)]
turnaround_AL_nil_L
    (R : List (ℕ × ℕ)) : (cfg_AL_n_n [] R) [target_tm]⊢⁺ cfg_BR_n_n [(0, 0)] R
mode_CL_ge1_halt
    (R : List (ℕ × ℕ)) (a b : ℕ) (Lp : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CL_n_n ((a + 1, b) :: Lp) R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
preimage_BR_nil_ge1_halt
    (a b : ℕ) (Lp : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR_n_n ((a + 1, b) :: Lp) []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack588_CL_halts
    ValidStack588 (cfg_CL_n_n [(1, 0)] []) ∧ ∃ cfg', ((cfg_CL_n_n [(1, 0)] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack588_AL_halts
    ValidStack588 (cfg_AL_n_n [(2, 0)] [(0, 0)]) ∧ ∃ cfg', ((cfg_AL_n_n [(2, 0)] [(0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack588_BR_nil_halts
    ValidStack588 (cfg_BR_n_n [(1, 0)] []) ∧ ∃ cfg', ((cfg_BR_n_n [(1, 0)] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_AL_ge2_cons_halt
    (a b d c : ℕ) (Lp R3 : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AL_n_n ((a + 2, b) :: Lp) ((d, c) :: R3)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack588_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack588 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack588 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 C> 1` | 1 | 1 of 1 cells wrong, 223,031 times | `mode_CL_ge1_halt`, `counterexample_validStack588_CL_halts` |
| `1 1 B> 0` | 2 | 1 of 2 cells wrong, 49,655,828 times | `preimage_BR_nil_ge1_halt`, `counterexample_validStack588_BR_nil_halts` |
| `1 1 A> 1 1` | 4 | 1 of 3 cells wrong, 49,544,116 times | `mode_AL_ge2_cons_halt`, `counterexample_validStack588_AL_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../holdouts/HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/Eqv_v3.v, line 8541](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L8541): proved to halt together with `1LB0LE_1RC0LA_1RA0RD_0LB---_0LF0RB_0RC1LE`

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Tracker: simulated to: 1.2e21 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^37.2 steps (estimated from a tape width of 2^43).
