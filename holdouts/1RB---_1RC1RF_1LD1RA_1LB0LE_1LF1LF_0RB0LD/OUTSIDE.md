# What others know about 1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RBHHH_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^573.3 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD`,
> an asymmetric `(1, 2)`-separator pair-stack (`dSym = 1, sSym = 0`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
halts_or_stack_of_halts
    {cfg : Cfg (Fin 2) (Fin 6)} (h : Halts cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystemMir cfg' ∨ (step target_tm cfg').isNone)
step_pop_0_0
    (m : RetMode) (W : tape) (R : List ℕ) (hclean : CleanR m R) : ∃ m_out R_out, ((modeCfg m (encL_pair 0 0 W) R) [target_tm]⊢⁺ modeCfg m_out W R_out) ∧ CleanR m_out R_out ∧ R_out.length + c_mode m = R.length + 1 + c_mode m_out
step_pop_0_1
    (m : RetMode) (W : tape) (R : List ℕ) (hclean : CleanR m R) : ∃ R_out, ((modeCfg m (encL_pair 0 1 W) R) [target_tm]⊢⁺ modeCfg .DL W R_out) ∧ CleanR .DL R_out ∧ R_out.length + c_mode m = R.length + c_mode .DL
step_four_left
    (m : RetMode) (V : tape) (R : List ℕ) (hclean : CleanR m R) : ∃ R_next, ((modeCfg m (1 >> 0 >> 0 >> 0 >> V) R) [target_tm]⊢⁺ brCfg (encL_pair 0 0 (1 >> V)) R_next) ∧ CleanBR R_next ∧ w_clean R_next + c_mode m = R.length + 1
step_two_ones
    (m : RetMode) (V : tape) (R : List ℕ) (hclean : CleanR m R) : Halts (modeCfg m (1 >> 1 >> V) R) ∨ ∃ R_next, ((modeCfg m (1 >> 1 >> V) R) [target_tm]⊢⁺ brCfg (1 >> 0 >> 0 >> V) R_next) ∧ CleanBR R_next ∧ w_clean R_next + c_mode m ≤ R.length
step_br_nil
    (U : tape) : ((brCfg U []) [target_tm]⊢⁺ modeCfg .C0L U [])
step_br_zero_nil
    (U : tape) : ((brCfg U [0]) [target_tm]⊢⁺ modeCfg .CL U [2])
step_dl_zero_two_dirty
    (a s : ℕ) (W : tape) (q : ℕ) (R_tail : List ℕ) : ((modeCfg .DL (encL_pair 0 2 (encL_pair a s W)) ((3 * q) :: 0 :: R_tail)) [target_tm]⊢⁺ brCfg (encL_pair 0 0 (encL_pair (a + 1) s W)) ((3 * q + 1) :: 0 :: R_tail))
step_dl_zero_one_dirty
    (U : tape) (q : ℕ) (R_tail : List ℕ) : ((modeCfg .DL (encL_pair 0 1 U) ((3 * q) :: 0 :: R_tail)) [target_tm]⊢⁺ modeCfg .DL U ((3 * (q + 1)) :: 0 :: R_tail))
generalBrout_closes
    (R : List ℕ) (a b : ℕ) (L : List (ℕ × ℕ)) {cfg : Cfg (Fin 2) (Fin 6)} (hstep : cfg [target_tm]⊢⁺ brCfg (encL_pair a (b % 2) (encRight L)) R) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystemMir cfg' ∨ (step target_tm cfg').isNone)
close_from_one_bot
    (b a_bot s_bot : ℕ) (L'' : List (ℕ × ℕ)) (R_sub : List ℕ) {cfg : Cfg (Fin 2) (Fin 6)} (hstep1 : cfg [target_tm]⊢⁺ brCfg (encL_pair 0 (b % 2 + 2) (encRight ((a_bot, s_bot) :: L''))) R_sub) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystemMir cfg' ∨ (step target_tm cfg').isNone)
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
step_br_one_cons
    (U : tape) (tail : List ℕ) : ((brCfg U (1 :: tail)) [target_tm]⊢⁺ brCfg (encL_pair 0 1 U) tail)
step_br_two_cons
    (U : tape) (tail : List ℕ) : ((brCfg U (2 :: tail)) [target_tm]⊢⁺ modeCfg .DL U (0 :: 0 :: tail))
step_br_add3_cons
    (U : tape) (d : ℕ) (tail : List ℕ) : ((brCfg U ((d + 3) :: tail)) [target_tm]⊢⁺ brCfg (encL_pair 0 1 U) (d :: tail))
step_br_zero_zero_cons
    (U : tape) (tail : List ℕ) : ((brCfg U (0 :: 0 :: tail)) [target_tm]⊢⁺ brCfg (encL_pair 0 2 U) tail)
step_br_zero_one_cons
    (a s : ℕ) (W : tape) (tail : List ℕ) : ((brCfg (encL_pair a s W) (0 :: 1 :: tail)) [target_tm]⊢⁺ brCfg (encL_pair 0 0 (encL_pair (a + 1) s W)) (0 :: tail))
step_br_zero_add2_cons
    (U : tape) (d2 : ℕ) (tail : List ℕ) : ((brCfg U (0 :: (d2 + 2) :: tail)) [target_tm]⊢⁺ brCfg (encL_pair 0 2 U) (d2 :: tail))
mode_ER_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_ER L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystemMir cfg' ∨ (step target_tm cfg').isNone)
mode_DL_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DL L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystemMir cfg' ∨ (step target_tm cfg').isNone)
mode_CL_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CL L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystemMir cfg' ∨ (step target_tm cfg').isNone)
mode_C0L_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_C0L L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystemMir cfg' ∨ (step target_tm cfg').isNone)
stack_system_closedMir
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystemMir cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystemMir cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_R04Short.v, line 6](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_R04Short.v#L6): `spec:  match next c with | Some c' => decode b c -[machine b]->+ decode b c' | None => halts (machine b) (decode b c) end`
- [verify/Eqv_WordPairs.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_WordPairs.v): the same table started in another state.
- [verify/Eqv_v2.v, line 7810](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L7810): proved to halt together with `1RB1RE_1LC1RF_1LA0LD_1LE1LE_0RA0LC_1RA---`

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Tracker: simulated to: 1.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^314.5 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^70,168 steps without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
