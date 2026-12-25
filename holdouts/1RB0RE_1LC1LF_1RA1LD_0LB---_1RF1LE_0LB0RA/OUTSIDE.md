# What others know about 1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RE_1LC1LF_1RA1LD_0LBHHH_1RF1LE_0LB0RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RE_1LC1LF_1RA1LD_0LBHHH_1RF1LE_0LB0RA.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^332.1 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA`,
> an asymmetric `(2, 1)`-separator pair-stack (`dSym = 1, sSym = 0`), paired in its E1
> class with `1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack598
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack598 cfg₀
halts_or_stack_of_halts
    {cfg : Cfg (Fin 2) (Fin 6)} (h : Halts cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
step_pop_0_0
    (m : RetMode) (W : tape) (R : List ℕ) (hclean : CleanR m R) : ∃ R_out, ((modeCfg m (encL_pair 0 0 W) R) [target_tm]⊢⁺ modeCfg .C0L W R_out) ∧ CleanR .C0L R_out ∧ count0 R_out + c_mode m = count0 R + 1 + c_mode .C0L
step_pop_0_1
    (m : RetMode) (W : tape) (R : List ℕ) (hclean : CleanR m R) : ∃ R_out, ((modeCfg m (encL_pair 0 1 W) R) [target_tm]⊢⁺ modeCfg .DL W R_out) ∧ CleanR .DL R_out ∧ count0 R_out + c_mode m = count0 R + c_mode .DL
step_four_left
    (m : RetMode) (V : tape) (R : List ℕ) (hclean : CleanR m R) : ∃ R_next, ((modeCfg m (1 >> 0 >> 0 >> 0 >> V) R) [target_tm]⊢⁺ brCfg (encL_pair 0 0 (1 >> V)) R_next) ∧ CleanBR R_next ∧ count0 R_next + c_mode m = count0 R + 1
step_two_ones
    (m : RetMode) (V : tape) (R : List ℕ) (hclean : CleanR m R) : Halts (modeCfg m (1 >> 1 >> V) R) ∨ ∃ R_next, ((modeCfg m (1 >> 1 >> V) R) [target_tm]⊢⁺ brCfg (1 >> 0 >> 0 >> V) R_next) ∧ CleanBR R_next ∧ count0 R_next + c_mode m ≤ count0 R
step_br_nil
    (U : tape) : ((brCfg U []) [target_tm]⊢⁺ modeCfg .C0L U [])
step_br_zero_nil
    (U : tape) : ((brCfg U [0]) [target_tm]⊢⁺ modeCfg .C0L U [1])
cleanOut_closes
    (R : List ℕ) (a b : ℕ) (L : List (ℕ × ℕ)) {cfg : Cfg (Fin 2) (Fin 6)} (hstep : cfg [target_tm]⊢⁺ brCfg (encL_pair a (b % 2) (encLeft L)) R) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
c0l_pop_zero_zero_step
    (L R : List (ℕ × ℕ)) : (cfg_C0L ((0, 0) :: L) R) [target_tm]⊢⁺ cfg_C0L L ((0, 0) :: R)
c0l_pop_zero_zero_steps
    (k : ℕ) (L R : List (ℕ × ℕ)) : (cfg_C0L (List.replicate k (0, 0) ++ L) R) [target_tm]⊢* cfg_C0L L (List.replicate k (0, 0) ++ R)
br_drain_one_steps
    (k : ℕ) (U : tape) (tail : List ℕ) : (brCfg U (List.replicate k 1 ++ tail)) [target_tm]⊢* brCfg ((encL_pair 0 1)^[k] U) tail
br_drain_add2_steps
    (k d : ℕ) (U : tape) (tail : List ℕ) : (brCfg U ((2 * k + d) :: tail)) [target_tm]⊢* brCfg ((encL_pair 0 0)^[k] U) (d :: tail)
mode_ER_nil_nonhalting
    (L : List (ℕ × ℕ)) : ∃ cfg', ((cfg_ER L []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_DL_nil_nonhalting
    (R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DL [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_DL_head_zero_nonhalting
    (b : ℕ) (L' R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DL ((0, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_C0L_head_zero_nonhalting
    (b : ℕ) (L' R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_C0L ((0, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
halts_or_validStack598_of_halts
    {cfg : Cfg (Fin 2) (Fin 6)} (h : Halts cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack598 cfg' ∨ (step target_tm cfg').isNone)
cleanOut_valid_closes
    (R : List ℕ) (a b : ℕ) (L : List (ℕ × ℕ)) {cfg : Cfg (Fin 2) (Fin 6)} (hstep : cfg [target_tm]⊢⁺ brCfg (encL_pair a (b % 2) (encLeft L)) R) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack598 cfg' ∨ (step target_tm cfg').isNone)
stack_system_steps_to_validStack598
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack598 cfg' ∨ (step target_tm cfg').isNone)
mode_ER_nonempty_nil_step
    (a b : ℕ) (L' : List (ℕ × ℕ)) : ((cfg_ER ((a, b) :: L') []) [target_tm]⊢⁺ cfg_DL ((a + 1, b) :: L') [(0, 0)])
mode_ER_nil_nil_step
    ((cfg_ER [] []) [target_tm]⊢⁺ cfg_DL [(0, 0)] [(0, 0)])
mode_C0L_single_one_step
    (b : ℕ) (R : List (ℕ × ℕ)) : ((cfg_C0L [(1, b)] R) [target_tm]⊢⁺ cfg_ER [] ((0, 0) :: R))
step_br_one_cons
    (U : tape) (tail : List ℕ) : ((brCfg U (1 :: tail)) [target_tm]⊢⁺ brCfg (encL_pair 0 1 U) tail)
step_br_add2_cons
    (U : tape) (d : ℕ) (tail : List ℕ) : ((brCfg U ((d + 2) :: tail)) [target_tm]⊢⁺ brCfg (encL_pair 0 0 U) (d :: tail))
step_br_zero_zero_cons
    (U : tape) (tail : List ℕ) : ((brCfg U (0 :: 0 :: tail)) [target_tm]⊢⁺ brCfg (encL_pair 0 2 U) tail)
step_br_zero_succ_cons
    (U : tape) (d2 : ℕ) (tail : List ℕ) : ((brCfg U (0 :: (d2 + 1) :: tail)) [target_tm]⊢⁺ brCfg (encL_pair 0 1 U) (d2 :: tail))
mode_ER_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_ER L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_DL_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DL L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_C0L_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_C0L L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_ER_valid_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_ER L R) [target_tm]⊢⁺ cfg') ∧ (ValidStack598 cfg' ∨ (step target_tm cfg').isNone)
mode_DL_valid_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DL L R) [target_tm]⊢⁺ cfg') ∧ (ValidStack598 cfg' ∨ (step target_tm cfg').isNone)
mode_C0L_valid_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_C0L L R) [target_tm]⊢⁺ cfg') ∧ (ValidStack598 cfg' ∨ (step target_tm cfg').isNone)
validStack598_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack598 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack598 cfg' ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_WordPairs.v, line 592](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_WordPairs.v#L592): `f_spec:  match f c with | Some c' => to_config b c -[machine b]->+ to_config b c' | None => halts (machine b) (to_config b c) end`
- [verify/Eqv_v3.v, line 1413](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L1413): proved to halt together with `1LB0LF_1RC1RE_1LA1RD_0LB---_0RB0LA_1LE1RF`

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Tracker: simulated to: 1.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^333.2 steps (trusted).
