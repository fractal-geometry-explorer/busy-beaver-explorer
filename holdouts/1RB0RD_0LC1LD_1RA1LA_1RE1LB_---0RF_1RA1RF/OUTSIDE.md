# What others know about 1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RD_0LC1LD_1RA1LA_1RE1LB_HHH0RF_1RA1RF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RD_0LC1LD_1RA1LA_1RE1LB_HHH0RF_1RA1RF.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Quadratic / Exponential Stack-Ladder.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF`.
>
> In the **Quadratic / Exponential Stack-Ladder** family, the machine enters a 4-mode (`BR`, `FL`,
> `AR`, `FL_0`) single-zero-separated `1`-run digit-stack system in 2 raw steps with a non-empty
> left-stack structural invariant.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 44 longer or further statements are only in the file.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List ℕ), ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a)
init_reaches_AR_zero_zero_one_three
    (init []) [target_tm]⊢⁺ (cfg_AR [00] [1, 3])
init_reaches_BR_one_zero_zero_three
    (init []) [target_tm]⊢⁺ (cfg_BR [1] [0, 0, 3])
rule_BR_nil_nil
    (cfg_BR [] []) [target_tm]⊢⁺ (cfg_AR [0] [])
rule_BR_zero_nil
    (L : List ℕ) : (cfg_BR (0 :: L) []) [target_tm]⊢⁺ (cfg_BR (bumpHead L) [0])
rule_BR_one_nil
    (L : List ℕ) : (cfg_BR (1 :: L) []) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead L)) [0])
rule_BR_add_two_nil
    (L : List ℕ) (a : ℕ) : (cfg_BR ((a + 2) :: L) []) [target_tm]⊢⁺ (cfg_AR (a :: L) [1])
rule_BR_nil_zero
    (R : List ℕ) : (cfg_BR [] (0 :: R)) [target_tm]⊢⁺ (cfg_AR [00] R)
rule_BR_nil_one
    (R : List ℕ) : (cfg_BR [] (1 :: R)) [target_tm]⊢⁺ (cfg_AR [10] R)
rule_BR_nil_add_two
    (R : List ℕ) (d : ℕ) : (cfg_BR [] ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_FL [00] (d :: R))
rule_FL_nil
    (R : List ℕ) : (cfg_FL [] R) [target_tm]⊢⁺ (cfg_AR [0] R)
rule_AR_nil
    (L : List ℕ) : (cfg_AR L []) [target_tm]⊢⁺ (cfg_BR (bumpHead L) [])
rule_AR_zero_nil
    (L : List ℕ) : ((cfg_AR L [0]) [target_tm]⊢⁺ (cfg_Halt L)) ∧ (step target_tm (cfg_Halt L)).isNone
rule_AR_zero_zero
    (L R : List ℕ) : (cfg_AR L (0 :: 0 :: R)) [target_tm]⊢⁺ (cfg_AR (0 :: 0 :: L) R)
rule_AR_zero_one
    (L R : List ℕ) : (cfg_AR L (0 :: 1 :: R)) [target_tm]⊢⁺ (cfg_AR (1 :: 0 :: L) R)
rule_AR_zero_add_two
    (L R : List ℕ) (d : ℕ) : (cfg_AR L (0 :: (d + 2) :: R)) [target_tm]⊢⁺ (cfg_FL (0 :: 0 :: L) (d :: R))
rule_AR_nil_succ
    (R : List ℕ) (d : ℕ) : (cfg_AR [] ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_BR [1] (d :: R))
rule_AR_zero_succ
    (L R : List ℕ) (d : ℕ) : (cfg_AR (0 :: L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead L) (0 :: d :: R))
rule_AR_one_succ
    (L R : List ℕ) (d : ℕ) : (cfg_AR (1 :: L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead L)) (0 :: d :: R))
rule_AR_add_two_succ
    (L R : List ℕ) (a d : ℕ) : (cfg_AR ((a + 2) :: L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_AR (a :: L) (1 :: d :: R))
rule_FL_transfer_all
    (L R : List ℕ) (a d k : ℕ) : (cfg_FL (a :: L) ((d + k) :: R)) [target_tm]⊢* (cfg_FL ((a + k) :: L) (d :: R))
rule_BR_add_two_all
    (L R : List ℕ) (a d k : ℕ) : (cfg_BR ((2 * k + a) :: L) (d :: R)) [target_tm]⊢* (cfg_BR (a :: L) ((d + 2 * k) :: R))
rule_AR_zero_pairs_all
    (L R : List ℕ) (k : ℕ) : (cfg_AR L (List.replicate (2 * k) 0 ++ R)) [target_tm]⊢* (cfg_AR (List.replicate (2 * k) 0 ++ L) R)
turnaround_FL_singleton_to_AR_one
    (L : List ℕ) (a d : ℕ) : (cfg_FL (a :: L) [d]) [target_tm]⊢⁺ (cfg_AR ((a + d + 1) :: L) [1])
rule_AR_drain_one_all
    (L R : List ℕ) (a k : ℕ) : (cfg_AR ((a + 2 * k) :: L) (1 :: R)) [target_tm]⊢* (cfg_AR (a :: L) (1 :: (List.replicate k 0 ++ R)))
sweep_AR_one_even
    (L R : List ℕ) (k : ℕ) : (cfg_AR ((2 * k) :: L) (1 :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead L) (List.replicate (k + 2) 0 ++ R))
sweep_AR_one_odd
    (L R : List ℕ) (k : ℕ) : (cfg_AR ((2 * k + 1) :: L) (1 :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead L)) (List.replicate (k + 2) 0 ++ R))
full_cycle_FL_singleton_odd_sum
    (L : List ℕ) (a d k : ℕ) (h : a + d + 1 = 2 * k) : ((cfg_FL (a :: L) [d]) [target_tm]⊢⁺ (cfg_BR (bumpHead L) (List.replicate (k + 2) 0))) ∧ ValidStack41 .BR (bumpHead L) (List.replicate (k + 2) 0)
full_cycle_FL_singleton_even_sum
    (L : List ℕ) (a d k : ℕ) (h : a + d + 1 = 2 * k + 1) : ((cfg_FL (a :: L) [d]) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead L)) (List.replicate (k + 2) 0))) ∧ ValidStack41 .BR (bumpHead (bumpHead L)) (List.replicate (k + 2) 0)
mode_BR_valid_nonhalting
    (L R : List ℕ) (hv : ValidStack41 .BR L R) : ∃ m' L' R', ((cfg_BR L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ ValidStack41 m' L' R'
mode_FL_valid_nonhalting
    (L R : List ℕ) (hv : ValidStack41 .FL L R) : ∃ m' L' R', ((cfg_FL L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ ValidStack41 m' L' R'
mode_AR_safe_valid_nonhalting
    (L R : List ℕ) (hv : ValidStack41 .AR L R) (hs : SafeAR41 R) : ∃ m' L' R', ((cfg_AR L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ ValidStack41 m' L' R'
counterexample_validStack41_AR_zero_nil_halts
    (a : ℕ) (L : List ℕ) : ValidStack41 .AR (a :: L) [0] ∧ ∃ cfg', ((cfg_AR (a :: L) [0]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack41_AR_odd_zeros_halts
    (a k : ℕ) (L : List ℕ) : ValidStack41 .AR (a :: L) (List.replicate (2 * (k + 1) + 1) 0) ∧ SafeAR41 (List.replicate (2 * (k + 1) + 1) 0) ∧ ∃ cfg', ((cfg_AR (a :: L) (List.replicate (2 * (k + 1) + 1) 0)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack41_FL_d_zero_halts
    (a d : ℕ) (L : List ℕ) : ValidStack41 .FL (a :: L) [d, 0] ∧ ∃ cfg', ((cfg_FL (a :: L) [d, 0]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack41_BR_one_d_zero_halts
    (L : List ℕ) (d : ℕ) : ValidStack41 .BR (1 :: L) [d, 0] ∧ ∃ cfg', ((cfg_BR (1 :: L) [d, 0]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
turnaround_AR_two_zero_one
    (L : List ℕ) : (cfg_AR (2 :: 0 :: L) [1]) [target_tm]⊢⁺ (cfg_AR (0 :: bumpHead L) [1, 3])
turnaround_AR_zero_three
    (L : List ℕ) : (cfg_AR L [0, 3]) [target_tm]⊢⁺ (cfg_AR (0 :: bumpHead L) [1, 3])
turnaround_AR_zero_three_to_BR
    (a : ℕ) (L' : List ℕ) : (cfg_AR (a :: L') [0, 3]) [target_tm]⊢⁺ (cfg_BR (a :: L') [2, 0, 3])
turnaround_AR_zero_add_two_zero_three
    (L : List ℕ) (d : ℕ) : (cfg_AR L [0, d + 2, 0, 3]) [target_tm]⊢⁺ (cfg_BR (d :: 0 :: L) [4, 0, 3])
turnaround_AR_odd_zeros_three
    (L : List ℕ) (k : ℕ) : (cfg_AR L (List.replicate (2 * k + 1) 0 ++ [3])) [target_tm]⊢⁺ (cfg_AR (0 :: bumpHead (List.replicate (2 * k) 0 ++ L)) [1, 3])
turnaround_AR_odd_zeros_one_three_shield
    (L P : List ℕ) (k : ℕ) : (cfg_AR L (List.replicate (2 * k + 1) 0 ++ 1 :: (P ++ [3]))) [target_tm]⊢⁺ (cfg_AR (1 :: 0 :: (List.replicate (2 * k) 0 ++ L)) (P ++ [3]))
turnaround_AR_odd_zeros_add_two_three_shield
    (L P : List ℕ) (k d1 : ℕ) : (cfg_AR L (List.replicate (2 * k + 1) 0 ++ (d1 + 2) :: (P ++ [3]))) [target_tm]⊢⁺ (cfg_AR ((d1 + 2) :: 0 :: (List.replicate (2 * k) 0 ++ L)) (P ++ [3]))
sweep_AR_one_three_even
    (L : List ℕ) (k : ℕ) : ((cfg_AR ((2 * k) :: L) [1, 3]) [target_tm]⊢⁺ (cfg_BR (bumpHead L) (List.replicate (k + 2) 0 ++ [3]))) ∧ ValidStack41 .BR (bumpHead L) (List.replicate (k + 2) 0 ++ [3]) ∧ HasConsRightThreeShield41 (List.replicate (k + 2) 0 ++ [3])
sweep_AR_one_three_odd
    (L : List ℕ) (k : ℕ) : ((cfg_AR ((2 * k + 1) :: L) [1, 3]) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead L)) (List.replicate (k + 2) 0 ++ [3]))) ∧ ValidStack41 .BR (bumpHead (bumpHead L)) (List.replicate (k + 2) 0 ++ [3]) ∧ HasConsRightThreeShield41 (List.replicate (k + 2) 0 ++ [3])
turnaround_AR_zero_zero_three
    (L : List ℕ) : (cfg_AR L [0, 0, 3]) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead L)) [001])
turnaround_AR_zero_one_three
    (L : List ℕ) : (cfg_AR L [0, 1, 3]) [target_tm]⊢⁺ (cfg_BR (0 :: L) [2, 2])
turnaround_AR_zero_one_three_zero
    (L' : List ℕ) : (cfg_AR (0 :: L') [0, 1, 3]) [target_tm]⊢⁺ (cfg_BR (bumpHead L') [0, 3, 2])
turnaround_AR_zero_one_three_one
    (L' : List ℕ) : (cfg_AR (1 :: L') [0, 1, 3]) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead L')) [0, 3, 2])
turnaround_AR_zero_one_three_add_two
    (a : ℕ) (L' : List ℕ) : (cfg_AR ((a + 2) :: L') [0, 1, 3]) [target_tm]⊢⁺ (cfg_AR (a :: L') [1, 3, 2])
sweep_BR_odd_to_AR
    (L' R' : List ℕ) (d k : ℕ) : (cfg_BR ((2 * k + 1) :: L') (d :: R')) [target_tm]⊢⁺ (cfg_AR ((d + 2 * k + 2) :: bumpHead L') R')
sweep_BR_even_to_BR_zero
    (L' R' : List ℕ) (d k : ℕ) : (cfg_BR ((2 * k) :: L') (d :: R')) [target_tm]⊢* (cfg_BR (0 :: L') ((d + 2 * k) :: R'))
turnaround_AR_even_zeros_three
    (L : List ℕ) (k : ℕ) : (cfg_AR L (List.replicate (2 * (k + 1)) 0 ++ [3])) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead (List.replicate (2 * k) 0 ++ L))) [001])
turnaround_AR_odd_zeros_one_three_to_BR
    (L : List ℕ) (k : ℕ) : (cfg_AR L (List.replicate (2 * k + 1) 0 ++ [1, 3])) [target_tm]⊢⁺ (cfg_BR (0 :: (List.replicate (2 * k) 0 ++ L)) [2, 2])
sweep_AR_any_one_three_to_BR
    (L : List ℕ) (a : ℕ) : ∃ L' R', ((cfg_AR (a :: L) [1, 3]) [target_tm]⊢⁺ (cfg_BR L' R')) ∧ ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R'
sweep_AR_one_even_three_shield
    (L P : List ℕ) (k : ℕ) : ((cfg_AR ((2 * k) :: L) (1 :: (P ++ [3]))) [target_tm]⊢⁺ (cfg_BR (bumpHead L) (List.replicate (k + 2) 0 ++ (P ++ [3])))) ∧ ValidStack41 .BR (bumpHead L) (List.replicate (k + 2) 0 ++ (P ++ [3])) ∧ HasConsRightThreeShield41 (List.replicate (k + 2) 0 ++ (P ++ [3]))
sweep_AR_one_odd_three_shield
    (L P : List ℕ) (k : ℕ) : ((cfg_AR ((2 * k + 1) :: L) (1 :: (P ++ [3]))) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead L)) (List.replicate (k + 2) 0 ++ (P ++ [3])))) ∧ ValidStack41 .BR (bumpHead (bumpHead L)) (List.replicate (k + 2) 0 ++ (P ++ [3])) ∧ HasConsRightThreeShield41 (List.replicate (k + 2) 0 ++ (P ++ [3]))
sweep_AR_any_one_three_shield_to_BR
    (L P : List ℕ) (a : ℕ) : ∃ L' R', ((cfg_AR (a :: L) (1 :: (P ++ [3]))) [target_tm]⊢⁺ (cfg_BR L' R')) ∧ ValidStack41 .BR L' R' ∧ HasConsRightThreeShield41 R'
sweep_AR_succ_even
    (L R' : List ℕ) (k d : ℕ) : (cfg_AR ((2 * k) :: L) ((d + 1) :: R')) [target_tm]⊢⁺ (cfg_BR (bumpHead L) (List.replicate (k + 1) 0 ++ (d :: R')))
sweep_AR_succ_odd
    (L R' : List ℕ) (k d : ℕ) : (cfg_AR ((2 * k + 1) :: L) ((d + 1) :: R')) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead L)) (List.replicate (k + 1) 0 ++ (d :: R')))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 1 0 0` | 2 | 1 of 2 cells wrong, 21,117,788 times | `rule_AR_zero_nil`, `counterexample_validStack41_AR_zero_nil_halts` |
| `F> 1 1 0 1 0 0` | 5 | 1 of 5 cells wrong, 6,282,705 times | `counterexample_validStack41_FL_d_zero_halts` |
| `A> 1 0 1 0 1 0 0` | 6 | 1 of 6 cells wrong, 1,656,110 times | `counterexample_validStack41_AR_odd_zeros_halts` |
| `F> 1 1 1 0 1 0 0` | 6 | 1 of 6 cells wrong, 3,724,288 times | `counterexample_validStack41_FL_d_zero_halts` |
| `0 1 1 B> 1 0 1 0 0` | 10 | 1 of 7 cells wrong, 1,604,360 times | `counterexample_validStack41_BR_one_d_zero_halts` |
| `F> 1 1 1 1 0 1 0 0` | 7 | 1 of 7 cells wrong, 2,420,816 times | `counterexample_validStack41_FL_d_zero_halts` |
| `0 1 1 B> 1 1 0 1 0 0` | 11 | 1 of 8 cells wrong, 21 times | `counterexample_validStack41_BR_one_d_zero_halts` |
| `F> 1 1 1 1 1 0 1 0 0` | 8 | 1 of 8 cells wrong, 1,555,738 times; always the cell 8 to the right | `counterexample_validStack41_FL_d_zero_halts` |

18 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Spaghetti.
- Newer tracker: Tangled, chaotic tape. No structure that helps a proof yet.
- Tracker: simulated to: 1.6e14 steps

## Used here

- DeepMind's map ran here for 218,103,807 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^11.2 steps (trusted).
