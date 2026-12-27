# What others know about 1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RAHHH.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^46.9 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---`,
> an asymmetric `(1, 2)`-separator pair-stack (`dSym = 1, sSym = 0`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack781
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack781 cfg₀
halts_or_stack_of_halts
    {cfg : Cfg (Fin 2) (Fin 6)} (h : Halts cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
step_br_nil
    (U : tape) : ((scanCfg .EL U []) [target_tm]⊢⁺ modeCfg .C0L U [])
step_br_zero_nil
    (U : tape) : ((scanCfg .EL U [0]) [target_tm]⊢⁺ modeCfg .AR U [00])
step_pop_0_0
    (m : RetMode) (W : tape) (R : List ℕ) (hclean : CleanR m R) : ∃ m_out R_out, ((modeCfg m (encL_pair 0 0 W) R) [target_tm]⊢⁺ modeCfg m_out W R_out) ∧ CleanR m_out R_out ∧ count0 R_out + c_mode m = count0 R + 1 + c_mode m_out
step_pop_0_1
    (m : RetMode) (W : tape) (R : List ℕ) (hclean : CleanR m R) : ∃ R_out, ((modeCfg m (encL_pair 0 1 W) R) [target_tm]⊢⁺ modeCfg .BR W R_out) ∧ CleanR .BR R_out ∧ count0 R_out + c_mode m = count0 R + c_mode .BR
step_four_left
    (m : RetMode) (V : tape) (R : List ℕ) (hclean : CleanR m R) : Halts (modeCfg m (1 >> 0 >> 0 >> 0 >> V) R) ∨ ∃ sc R_next, ((modeCfg m (1 >> 0 >> 0 >> 0 >> V) R) [target_tm]⊢⁺ scanCfg sc (encL_pair 0 0 (1 >> V)) R_next) ∧ CleanScan sc R_next ∧ w_scan sc R_next + c_mode m = count0 R + 1
step_two_ones
    (m : RetMode) (V : tape) (R : List ℕ) (hclean : CleanR m R) : Halts (modeCfg m (1 >> 1 >> V) R) ∨ ∃ sc R_next, ((modeCfg m (1 >> 1 >> V) R) [target_tm]⊢⁺ scanCfg sc (1 >> 0 >> 0 >> V) R_next) ∧ CleanScan sc R_next ∧ w_scan sc R_next + c_mode m = count0 R
scan_closes
    (sc : ScanMode) (R : List ℕ) (a b : ℕ) (L : List (ℕ × ℕ)) {cfg : Cfg (Fin 2) (Fin 6)} (hstep : cfg [target_tm]⊢⁺ scanCfg sc (encL_pair a (b % 2) (encRight L)) R) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
close_from_one_bot
    (sc : ScanMode) (b a_bot s_bot : ℕ) (L'' : List (ℕ × ℕ)) (R_sub : List ℕ) {cfg : Cfg (Fin 2) (Fin 6)} (hstep1 : cfg [target_tm]⊢⁺ scanCfg sc (encL_pair 0 (b % 2 + 2) (encRight ((a_bot, s_bot) :: L''))) R_sub) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
mode_BR_headZero_nonhalting
    (L R : List (ℕ × ℕ)) (hL : HeadZero L) : ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AR_zero_or_single_one_nonhalting
    (b : ℕ) (L' R : List (ℕ × ℕ)) : (∃ cfg', ((cfg_AR ((0, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg') ∧ (∃ cfg', ((cfg_AR [(1, b)] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg')
mode_C0L_zero_or_single_one_nonhalting
    (b : ℕ) (L' R : List (ℕ × ℕ)) : (∃ cfg', ((cfg_C0L ((0, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg') ∧ (∃ cfg', ((cfg_C0L [(1, b)] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg')
c0l_zero_sep0_step
    (L R : List (ℕ × ℕ)) : ((cfg_C0L ((0, 0) :: L) R) [target_tm]⊢⁺ cfg_C0L L ((0, 0) :: R))
c0l_zero_sep0_drain
    (k : ℕ) (L R : List (ℕ × ℕ)) : ((cfg_C0L (List.replicate k (0, 0) ++ L) R) [target_tm]⊢* cfg_C0L L (List.replicate k (0, 0) ++ R))
br_zero_sep1_step
    (L R : List (ℕ × ℕ)) : ((cfg_BR ((0, 1) :: L) R) [target_tm]⊢⁺ cfg_BR L ((1, 0) :: R))
br_zero_sep1_drain
    (k : ℕ) (L R : List (ℕ × ℕ)) : ((cfg_BR (List.replicate k (0, 1) ++ L) R) [target_tm]⊢* cfg_BR L (List.replicate k (1, 0) ++ R))
cl_peel2_step
    (d : ℕ) (L R : List (ℕ × ℕ)) : ((cfg_CL L ((d + 2, 0) :: R)) [target_tm]⊢⁺ cfg_CL ((0, 0) :: L) ((d, 0) :: R))
cl_peel2_drain
    (k d : ℕ) (L R : List (ℕ × ℕ)) : ((cfg_CL L ((d + 2 * k, 0) :: R)) [target_tm]⊢* cfg_CL (List.replicate k (0, 0) ++ L) ((d, 0) :: R))
mode_CL_nil_nil_step
    ((cfg_CL [] []) [target_tm]⊢⁺ cfg_BR [(0, 0)] [(0, 0)])
mode_AR_nil_add1_step
    (d' c : ℕ) (R' : List (ℕ × ℕ)) : ((cfg_AR [] ((d' + 1, c) :: R')) [target_tm]⊢⁺ cfg_CL [(0, 0), (0, 0)] ((d', 0) :: R'))
mode_AR_succ2_add1_step
    (a' b d' c : ℕ) (L' R' : List (ℕ × ℕ)) : ((cfg_AR ((a' + 2, b) :: L') ((d' + 1, c) :: R')) [target_tm]⊢⁺ cfg_CL ((0, 1) :: (a', b) :: L') ((d', 0) :: R'))
step_br_zero_zero_cons
    (U : tape) (tail : List ℕ) : ((scanCfg .EL U (0 :: 0 :: tail)) [target_tm]⊢⁺ scanCfg .EL (encL_pair 0 2 U) tail)
step_br_zero_one_cons
    (U : tape) (tail : List ℕ) : ((scanCfg .EL U (0 :: 1 :: tail)) [target_tm]⊢⁺ scanCfg .AL (encL_pair 0 2 U) tail)
step_br_zero_add2_cons
    (U : tape) (d2 : ℕ) (tail : List ℕ) : ((scanCfg .EL U (0 :: (d2 + 2) :: tail)) [target_tm]⊢⁺ scanCfg .CL (encL_pair 0 2 U) (d2 :: tail))
step_br_one_cons
    (U : tape) (tail : List ℕ) : ((scanCfg .EL U (1 :: tail)) [target_tm]⊢⁺ scanCfg .EL (encL_pair 0 1 U) tail)
step_br_two_cons
    (U : tape) (tail : List ℕ) : ((scanCfg .EL U (2 :: tail)) [target_tm]⊢⁺ scanCfg .AL (encL_pair 0 1 U) tail)
step_br_add3_cons
    (U : tape) (d : ℕ) (tail : List ℕ) : ((scanCfg .EL U ((d + 3) :: tail)) [target_tm]⊢⁺ scanCfg .CL (encL_pair 0 1 U) (d :: tail))
step_cr_zero_cons
    (U : tape) (tail : List ℕ) : ((scanCfg .AL U (0 :: tail)) [target_tm]⊢⁺ scanCfg .EL (encL_pair 0 1 U) tail)
step_cr_one_cons
    (U : tape) (tail : List ℕ) : ((scanCfg .AL U (1 :: tail)) [target_tm]⊢⁺ scanCfg .AL (encL_pair 0 1 U) tail)
step_cr_add2_cons
    (U : tape) (d : ℕ) (tail : List ℕ) : ((scanCfg .AL U ((d + 2) :: tail)) [target_tm]⊢⁺ scanCfg .CL (encL_pair 0 1 U) (d :: tail))
step_er_zero_cons
    (U : tape) (tail : List ℕ) : ((scanCfg .CL U (0 :: tail)) [target_tm]⊢⁺ scanCfg .EL (encL_pair 0 0 U) tail)
step_er_one_cons
    (U : tape) (tail : List ℕ) : ((scanCfg .CL U (1 :: tail)) [target_tm]⊢⁺ scanCfg .AL (encL_pair 0 0 U) tail)
step_er_add2_cons
    (U : tape) (d : ℕ) (tail : List ℕ) : ((scanCfg .CL U ((d + 2) :: tail)) [target_tm]⊢⁺ scanCfg .CL (encL_pair 0 0 U) (d :: tail))
mode_CL_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CL L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_BR_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_AR_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AR L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_C0L_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_C0L L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
validStack781_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack781 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack781 cfg' ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_R04Short.v, line 7](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_R04Short.v#L7): `spec:  match next c with | Some c' => decode b c -[machine b]->+ decode b c' | None => halts (machine b) (decode b c) end`
- [verify/Eqv_WordPairs.v, line 533](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_WordPairs.v#L533): `f_spec:  match f c with | Some c' => to_config b c -[machine b]->+ to_config b c' | None => halts (machine b) (to_config b c) end`

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Tracker: simulated to: 1.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^70,169 steps (trusted).
