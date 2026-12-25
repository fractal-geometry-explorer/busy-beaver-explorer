# What others know about 1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_HHH1RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_HHH1RC.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^0.9 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC`,
> a 6-mode asymmetric `(3, 2)`-separator pair-stack (`dSym = 1, sSym = 0`) with mod-3
> separator sweeps.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_inv507
    ∃ m L R, ((init []) [target_tm]⊢⁺ evalStackCfg m L R) ∧ Inv507 m L R
f_chain
    (R : List (ℕ × ℕ)) : ∀ (Z : tape) (L' : List (ℕ × ℕ)), 1 >> Z = encLeft L' → ∃ cfg', ((Z {{F}}> (encRight R)) [target_tm]⊢* cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
mode_C0_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hR : AllRightSepZero R) : ∃ m' L' R', ((cfg_C0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ AllRightSepZero R'
mode_D0_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hR : AllRightSepZero R) : ∃ m' L' R', ((cfg_D0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ AllRightSepZero R'
mode_DL_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hR : AllRightSepZero R) : ∃ m' L' R', ((cfg_DL L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ AllRightSepZero R'
d0_succ_step
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_D0 ((a + 1, b) :: L) R) [target_tm]⊢⁺ cfg_D0 ((a, b) :: L) (bumpHead R)
d0_succ_two_steps
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_D0 ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_D0 ((a, b) :: L) (bumpHead (bumpHead R))
dl_ge2_step
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_DL ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_DL ((a, b) :: L) ((0, 0) :: R)
dl_ge4_two_steps
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_DL ((a + 4, b) :: L) R) [target_tm]⊢⁺ cfg_DL ((a, b) :: L) ((0, 0) :: (0, 0) :: R)
mode_A0_safe_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hR : AllRightSepZero R) (hsafe : SafeA507 R) : ∃ m' L' R', ((cfg_A0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ AllRightSepZero R'
mode_AL1_safe_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hR : AllRightSepZero R) (hsafe : SafeA507 R) : ∃ m' L' R', ((cfg_AL1 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ AllRightSepZero R'
mode_B0_safe_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hR : AllRightSepZero R) (hsafe : SafeB0_507 R) : ∃ m' L' R', ((cfg_B0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ AllRightSepZero R'
c0_step
    (L R : List (ℕ × ℕ)) : (cfg_C0 L R) [target_tm]⊢⁺ cfg_DL L (bumpHead R)
turnaround_B0_nil
    (L : List (ℕ × ℕ)) : (cfg_B0 L []) [target_tm]⊢⁺ cfg_DL (bumpHead L) [(0, 0)]
turnaround_D0_nil
    (R : List (ℕ × ℕ)) : (cfg_D0 [] R) [target_tm]⊢⁺ cfg_DL [(0, 0)] (bumpHead R)
mode_B0_singleton_zero_halts
    (L : List (ℕ × ℕ)) : Inv507 .B0 L [(0, 0)] ∧ ∃ cfg', ((cfg_B0 L [(0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_A0_singleton_one_halts
    (L : List (ℕ × ℕ)) : Inv507 .A0 L [(1, 0)] ∧ ∃ cfg', ((cfg_A0 L [(1, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_DL_zero_singleton_zero_halts
    Inv507 .DL [(0, 0)] [(0, 0)] ∧ ∃ cfg', ((cfg_DL [(0, 0)] [(0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_BR_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', (((encLeft L) {{B}}> (encRight R)) [target_tm]⊢* cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_A0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_A0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_AL1_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AL1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_B0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_B0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_C0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_C0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_D0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_D0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_DL_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DL L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Tracker class: Bouncer + Chaotic Edge.
- Newer tracker: A regular bouncer with an irregular edge that does not repeat.
- Tracker: simulated to: 4.9e12 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^9.8 steps (trusted).
