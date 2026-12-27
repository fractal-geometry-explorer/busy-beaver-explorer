# What others know about 1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RBHHH_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Halving Tower (2-Adic Stack).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC`.
>
> In the **Halving Tower (2-Adic Stack)** family, the machine reduces to a 3-mode (`DR`, `FL`, `DB`)
> single-zero-separated digit-stack system governed by parity-peeling drain transitions
> (`dr1_drain_plus2_steps`, `fl1_drain_plus2_steps`) and a closed `ValidStack18` invariant.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 3 longer or further statements are only in the file.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack18
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack18 cfg₀
close_DR1
    (L R : List ℕ) : ∃ cfg', ((cfg_DR1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
close_FL1
    (L R : List ℕ) : ∃ cfg', ((cfg_FL1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
step_entry_DB1_one
    (L3 : List ℕ) (d : ℕ) (R' : List ℕ) : (cfg_DB1 (1 :: L3) (d :: R')) [target_tm]⊢⁺ ModeDR [0] ((d + 1) :: R') (0 >> enc1 L3)
exit_DB_nil
    (L3 R : List ℕ) : (ModeDB [] R (0 >> enc1 L3)) [target_tm]⊢⁺ cfg_FL1 (inc1 (inc1 L3)) R
exit_FL_zero
    (L3 R : List ℕ) : (ModeFL [0] R (0 >> enc1 L3)) [target_tm]⊢⁺ cfg_DB1 L3 (0 :: R)
exit_FL_zero_zero
    (L3 R : List ℕ) : (ModeFL [00] R (0 >> enc1 L3)) [target_tm]⊢⁺ cfg_FL1 (1 :: L3) (inc1 (inc1 R))
exit_FL_one
    (L3 R : List ℕ) : (ModeFL [1] R (0 >> enc1 L3)) [target_tm]⊢⁺ cfg_DR1 (inc1 (inc1 L3)) (0 :: R)
step_DR_plus2
    (M : List ℕ) (d : ℕ) (R : List ℕ) (Z : tape) : (ModeDR M ((d + 2) :: R) Z) [target_tm]⊢⁺ ModeDR (0 :: M) (d :: R) Z
dr_drain_steps
    (k d : ℕ) (M R : List ℕ) (Z : tape) : (ModeDR M ((2 * k + d) :: R) Z) [target_tm]⊢* ModeDR (List.replicate k 0 ++ M) (d :: R) Z
step_DB_zero
    (M R : List ℕ) (Z : tape) : (ModeDB (0 :: M) R Z) [target_tm]⊢⁺ ModeDB M (inc2 R) Z
db_pop_zeros
    (k : ℕ) (M R : List ℕ) (Z : tape) : (ModeDB (List.replicate k 0 ++ M) R Z) [target_tm]⊢* ModeDB M (inc2^[k] R) Z
step_FL_two_zero_zero
    (M R : List ℕ) (Z : tape) : (ModeFL (2 :: 0 :: 0 :: M) R Z) [target_tm]⊢⁺ ModeFL (2 :: M) (2 :: R) Z
fl_drain_zeros_pair
    (k : ℕ) (M R : List ℕ) (Z : tape) : (ModeFL (2 :: (List.replicate (2 * k) 0 ++ M)) R Z) [target_tm]⊢* ModeFL (2 :: M) (List.replicate k 2 ++ R) Z
step_FL_plus2
    (a : ℕ) (M R : List ℕ) (Z : tape) : (ModeFL ((a + 2) :: M) R Z) [target_tm]⊢⁺ ModeFL (a :: M) (0 :: R) Z
fl_drain_odd_to_one
    (e : ℕ) (M R : List ℕ) (Z : tape) : (ModeFL ((2 * e + 1) :: M) R Z) [target_tm]⊢* ModeFL (1 :: M) (List.replicate e 0 ++ R) Z
step_DR_one
    (M R : List ℕ) (Z : tape) : (ModeDR M (1 :: R) Z) [target_tm]⊢⁺ ModeDB (0 :: M) R Z
bounce_DR_odd
    (m : ℕ) (M R : List ℕ) (Z : tape) : (ModeDR M ((2 * m + 1) :: R) Z) [target_tm]⊢⁺ ModeDB M (inc2^[m + 1] R) Z
step_DR_zero_nil
    (a : ℕ) (M : List ℕ) (Z : tape) : (ModeDR (a :: M) [0] Z) [target_tm]⊢⁺ ModeFL ((a + 2) :: M) [0] Z
step_DB_plus2
    (a : ℕ) (M R : List ℕ) (Z : tape) : (ModeDB ((a + 2) :: M) R Z) [target_tm]⊢⁺ ModeDR (a :: M) (inc3 R) Z
bounce_DB_plus2_even
    (a r : ℕ) (M R' : List ℕ) (Z : tape) : (ModeDB ((a + 2) :: M) ((2 * r) :: R') Z) [target_tm]⊢⁺ ModeDB (a :: M) (inc2^[r + 2] R') Z
step_entry_ModeDB_one
    (M : List ℕ) (d : ℕ) (R' : List ℕ) (Z : tape) : (ModeDB (1 :: M) (d :: R') Z) [target_tm]⊢⁺ ModeDR [0] ((d + 1) :: R') (0 >> encM M Z)
exit_DB_nil_Z
    (L3 R : List ℕ) : (ModeDB [] R (0 >> (0 >> enc1 L3))) [target_tm]⊢⁺ cfg_FL1 (1 :: L3) R
step_FL_two_zero_Z'
    (M R : List ℕ) (Z : tape) : (ModeFL [2, 0] R (0 >> encM M Z)) [target_tm]⊢⁺ ModeFL (1 :: M) (2 :: R) Z
step_FL_two_Z'
    (M R : List ℕ) (Z : tape) : (ModeFL [2] R (0 >> encM M Z)) [target_tm]⊢⁺ ModeDB M (0 :: 0 :: R) Z
step_FL_zero_succ
    (a : ℕ) (M R : List ℕ) (Z : tape) : (ModeFL (0 :: (a + 1) :: M) R Z) [target_tm]⊢⁺ ModeDB (a :: M) (inc2 R) Z
step_FL_two_succ
    (a : ℕ) (M R : List ℕ) (Z : tape) : (ModeFL (2 :: (a + 1) :: M) R Z) [target_tm]⊢⁺ ModeDB (a :: M) (2 :: R) Z
bounce_DB_plus2_odd_even
    (a k : ℕ) (M : List ℕ) (Z : tape) : (ModeDB ((a + 2) :: M) [2 * (2 * k) + 1] Z) [target_tm]⊢⁺ ModeFL (a :: M) (0 :: 2 :: List.replicate k 2 ++ [0]) Z
bounce_DB_plus2_odd_odd
    (a k : ℕ) (M : List ℕ) (Z : tape) : (ModeDB ((a + 2) :: M) [2 * (2 * k + 1) + 1] Z) [target_tm]⊢⁺ ModeFL (0 :: a :: M) (0 :: List.replicate (k + 1) 2 ++ [0]) Z
bounce_DB_one_even_nil
    (L3 : List ℕ) (r : ℕ) (R' : List ℕ) : (ModeDB [1] ((2 * r) :: R') (0 >> enc1 L3)) [target_tm]⊢⁺ cfg_FL1 (1 :: L3) (inc2^[r + 2] R')
bounce_DB_one_odd_even
    (M : List ℕ) (k : ℕ) (Z : tape) : (ModeDB (1 :: M) [2 * (2 * k) + 1] Z) [target_tm]⊢⁺ ModeFL (1 :: M) (2 :: List.replicate k 2 ++ [0]) Z
bounce_DB_one_odd_odd
    (M : List ℕ) (k : ℕ) (Z : tape) : (ModeDB (1 :: M) [2 * (2 * k + 1) + 1] Z) [target_tm]⊢⁺ ModeDB M (0 :: 0 :: List.replicate (k + 1) 2 ++ [0]) Z
close_DB1_one
    (L3 : List ℕ) (d : ℕ) (R' : List ℕ) : ∃ cfg', ((cfg_DB1 (1 :: L3) (d :: R')) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
close_DB1
    (L R : List ℕ) : ∃ cfg', ((cfg_DB1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
step_DR1_plus2
    (L : List ℕ) (d : ℕ) (R : List ℕ) : (cfg_DR1 L ((d + 2) :: R)) [target_tm]⊢⁺ cfg_DR1 (0 :: L) (d :: R)
dr1_drain_plus2_steps
    (k d : ℕ) (L R : List ℕ) : (cfg_DR1 L ((2 * k + d) :: R)) [target_tm]⊢* cfg_DR1 (List.replicate k 0 ++ L) (d :: R)
step_FL1_plus2
    (a : ℕ) (L R : List ℕ) : (cfg_FL1 ((a + 2) :: L) R) [target_tm]⊢⁺ cfg_FL1 (a :: L) (0 :: R)
fl1_drain_plus2_steps
    (k a : ℕ) (L R : List ℕ) : (cfg_FL1 ((2 * k + a) :: L) R) [target_tm]⊢* cfg_FL1 (a :: L) (List.replicate k 0 ++ R)
step_DB1_zero
    (L R : List ℕ) : (cfg_DB1 (0 :: L) R) [target_tm]⊢⁺ cfg_DB1 L (inc2 R)
db1_pop_zeros_steps
    (k : ℕ) (L R : List ℕ) : (cfg_DB1 (List.replicate k 0 ++ L) R) [target_tm]⊢* cfg_DB1 L (inc2^[k] R)
close_DR1_nonhalting
    (L R : List ℕ) : ∃ cfg', ((cfg_DR1 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_DR_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .DR L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
close_FL1_nil_nonhalting
    (R : List ℕ) : ∃ cfg', ((cfg_FL1 [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
close_FL1_head_zero_nonhalting
    (L' R : List ℕ) : ∃ cfg', ((cfg_FL1 (0 :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
close_FL1_head_add2_nonhalting
    (a : ℕ) (L' R : List ℕ) : ∃ cfg', ((cfg_FL1 ((a + 2) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
close_DB1_nil_nonhalting
    (R : List ℕ) : ∃ cfg', ((cfg_DB1 [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
close_DB1_head_zero_nonhalting
    (L' R : List ℕ) : ∃ cfg', ((cfg_DB1 (0 :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
close_DB1_head_add2_nonhalting
    (a : ℕ) (L' R : List ℕ) : ∃ cfg', ((cfg_DB1 ((a + 2) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
close_DB1_one_valid
    (L3 : List ℕ) (d : ℕ) (R' : List ℕ) : ∃ cfg', ((cfg_DB1 (1 :: L3) (d :: R')) [target_tm]⊢⁺ cfg') ∧ (ValidStack18 cfg' ∨ (step target_tm cfg').isNone)
close_DR1_valid
    (L R : List ℕ) : ∃ cfg', ((cfg_DR1 L R) [target_tm]⊢⁺ cfg') ∧ (ValidStack18 cfg' ∨ (step target_tm cfg').isNone)
close_FL1_valid
    (L R : List ℕ) : ∃ cfg', ((cfg_FL1 L R) [target_tm]⊢⁺ cfg') ∧ (ValidStack18 cfg' ∨ (step target_tm cfg').isNone)
close_DB1_valid
    (L R : List ℕ) : ∃ cfg', ((cfg_DB1 L R) [target_tm]⊢⁺ cfg') ∧ (ValidStack18 cfg' ∨ (step target_tm cfg').isNone)
stack_system_steps_to_validStack18
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack18 cfg' ∨ (step target_tm cfg').isNone)
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
exit_FL_one_cons_halt
    (a : ℕ) (M R : List ℕ) (Z : tape) : ∃ cfg', ((ModeFL (1 :: a :: M) R Z) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
step_DR_zero_cons
    (a : ℕ) (M : List ℕ) (d' : ℕ) (R'' : List ℕ) (Z : tape) : (ModeDR (a :: M) (0 :: d' :: R'') Z) [target_tm]⊢⁺ ModeDR ((a + 2) :: M) (d' :: R'') Z
step_DB_nil_cons
    (a : ℕ) (M' R : List ℕ) (Z : tape) : (ModeDB [] R (0 >> encM (a :: M') Z)) [target_tm]⊢⁺ ModeFL ((a + 2) :: M') R Z
step_FL_zero_zero_cons
    (a : ℕ) (M R : List ℕ) (Z : tape) : (ModeFL (0 :: 0 :: a :: M) R Z) [target_tm]⊢⁺ ModeFL ((a + 2) :: M) (inc2 R) Z
step_FL_two_zero_cons
    (a : ℕ) (M R : List ℕ) (Z : tape) : (ModeFL (2 :: 0 :: a :: M) R Z) [target_tm]⊢⁺ ModeFL (a :: M) (0 :: 2 :: R) Z
```

## Wiki and community tracker

- Tracker class: Chaotic 1dCA-like in bouncer.
- Tracker note: Should be CTL-able
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 4.9e12 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^13.0 steps (trusted).
