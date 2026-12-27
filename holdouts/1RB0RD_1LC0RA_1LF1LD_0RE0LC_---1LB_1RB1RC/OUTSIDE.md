# What others know about 1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RD_1LC0RA_1LF1LD_0RE0LC_HHH1LB_1RB1RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RD_1LC0RA_1LF1LD_0RE0LC_HHH1LB_1RB1RC.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Quadratic / Exponential Stack-Ladder. Their stated simulation reach: 10^32.9 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC`.
>
> In the **Quadratic / Exponential Stack-Ladder** family, the machine enters a 5-mode (`AR`, `B`,
> `BL`, `CL`, `F`) single-zero-separated `1`-run digit-stack system in 1 raw step.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 78 longer or further statements are only in the file.

```text
init_to_cfg_B
    (init []) [target_tm]⊢⁺ (cfg_B [0] [])
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List ℕ), ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a)
init_reaches_F_zero_five_evenPrefixRight35
    ((init []) [target_tm]⊢⁺ (cfg_F [] [0, 5])) ∧ EvenPrefixRight35 [0, 5]
rule_AR_nil
    (L : List ℕ) : ((cfg_AR L []) [target_tm]⊢⁺ (cfg_Halt_AR_nil L)) ∧ (step target_tm (cfg_Halt_AR_nil L)).isNone
rule_AR_zero_nil
    (L : List ℕ) : (cfg_AR L [0]) [target_tm]⊢⁺ (cfg_F L [0])
rule_AR_add_one
    (L R : List ℕ) (d : ℕ) : (cfg_AR L ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_F L (0 :: d :: R))
rule_B_nil
    (R : List ℕ) : (cfg_B [] R) [target_tm]⊢⁺ (cfg_F [] (bumpHead (bumpHead R)))
rule_B_zero
    (L R : List ℕ) : (cfg_B (0 :: L) R) [target_tm]⊢⁺ (cfg_B L (bumpHead (bumpHead R)))
rule_B_one_nil
    (R : List ℕ) : (cfg_B [1] R) [target_tm]⊢⁺ (cfg_F [] (0 :: bumpHead (bumpHead R)))
rule_B_two
    (L R : List ℕ) : (cfg_B (2 :: L) R) [target_tm]⊢⁺ (cfg_B L (0 :: bumpHead (bumpHead R)))
rule_B_add_three
    (L R : List ℕ) (a : ℕ) : (cfg_B ((a + 3) :: L) R) [target_tm]⊢⁺ (cfg_CL (a :: L) (bumpHead (bumpHead R)))
rule_BL_nil
    (L : List ℕ) : (cfg_BL L []) [target_tm]⊢⁺ (cfg_B (0 :: L) [])
rule_BL_zero
    (L R : List ℕ) : (cfg_BL L (0 :: R)) [target_tm]⊢⁺ (cfg_BL (0 :: L) R)
rule_BL_one_nil
    (L : List ℕ) : (cfg_BL L [1]) [target_tm]⊢⁺ (cfg_AR (0 :: L) [])
rule_BL_add_two
    (L R : List ℕ) (d : ℕ) : (cfg_BL L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_AR (0 :: L) (d :: R))
rule_CL_nil
    (R : List ℕ) : (cfg_CL [] R) [target_tm]⊢⁺ (cfg_B [] (0 :: R))
rule_CL_zero_nil
    (R : List ℕ) : (cfg_CL [0] R) [target_tm]⊢⁺ (cfg_F [] (0 :: 0 :: R))
rule_CL_one
    (L R : List ℕ) : (cfg_CL (1 :: L) R) [target_tm]⊢⁺ (cfg_B L (0 :: 0 :: R))
rule_CL_add_two
    (L R : List ℕ) (a : ℕ) : (cfg_CL ((a + 2) :: L) R) [target_tm]⊢⁺ (cfg_CL (a :: L) (0 :: R))
rule_F_nil
    (L : List ℕ) : (cfg_F L []) [target_tm]⊢⁺ (cfg_B (bumpHead L) [])
rule_F_zero
    (L R : List ℕ) : (cfg_F L (0 :: R)) [target_tm]⊢⁺ (cfg_BL (bumpHead L) R)
rule_F_one_nil
    (L : List ℕ) : (cfg_F L [1]) [target_tm]⊢⁺ (cfg_AR (bumpHead L) [])
rule_F_add_two
    (L R : List ℕ) (d : ℕ) : (cfg_F L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_AR (bumpHead L) (d :: R))
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z :: R)))
rule_CL_sub_two_all
    (L R : List ℕ) (a k : ℕ) : (cfg_CL ((a + 2 * k) :: L) R) [target_tm]⊢* (cfg_CL (a :: L) (List.replicate k 0 ++ R))
rule_CL_add_two_all_step
    (L R : List ℕ) (a k : ℕ) : (cfg_CL ((a + 2 * k + 2) :: L) R) [target_tm]⊢⁺ (cfg_CL (a :: L) (0 :: (List.replicate k 0 ++ R)))
rule_B_zeros_all
    (L R : List ℕ) (k : ℕ) : (cfg_B (List.replicate k 0 ++ L) R) [target_tm]⊢* (cfg_B L ((bumpHead ∘ bumpHead)^[k] R))
rule_BL_zeros_all
    (L R : List ℕ) (k : ℕ) : (cfg_BL L (List.replicate k 0 ++ R)) [target_tm]⊢* (cfg_BL (List.replicate k 0 ++ L) R)
turnaround_BL_nil
    (L : List ℕ) : (cfg_BL L []) [target_tm]⊢⁺ (cfg_B L [1])
mode_B_nonhalting
    (L R : List ℕ) : ∃ m' L' R', (cfg_B L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R'
mode_BL_nonhalting
    (L R : List ℕ) : ∃ m' L' R', (cfg_BL L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R'
mode_CL_nonhalting
    (L R : List ℕ) : ∃ m' L' R', (cfg_CL L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R'
mode_F_nonhalting
    (L R : List ℕ) : ∃ m' L' R', (cfg_F L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R'
turnaround_B_nil_F_one
    (cfg_B [] []) [target_tm]⊢⁺ cfg_AR [0] []
turnaround_CL_nil_B
    (R : List ℕ) : (cfg_CL [] R) [target_tm]⊢⁺ cfg_F [] (bumpHead (bumpHead (0 :: R)))
preimage_BL_one_nil_halts
    (L : List ℕ) : ∃ cfg', ((cfg_BL L [1]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
preimage_F_one_nil_halts
    (L : List ℕ) : ∃ cfg', ((cfg_F L [1]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
preimage_BL_zero_one_nil_halts
    (L : List ℕ) : ∃ cfg', ((cfg_BL L [01]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
preimage_F_zero_one_nil_halts
    (L : List ℕ) : ∃ cfg', ((cfg_F L [01]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack376_AR_nil_halts
    ValidStack376 .AR [0] [] ∧ ∃ cfg', ((evalStackCfg1 .AR [0] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack376_F_one_nil_halts
    ValidStack376 .F [0] [1] ∧ ∃ cfg', ((evalStackCfg1 .F [0] [1]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
rule_F_add_three_step
    (L R : List ℕ) (d : ℕ) : (cfg_F L ((d + 3) :: R)) [target_tm]⊢⁺ (cfg_BL (bumpHead (bumpHead L)) (d :: R))
rule_BL_add_three_step
    (L R : List ℕ) (d : ℕ) : (cfg_BL L ((d + 3) :: R)) [target_tm]⊢⁺ (cfg_BL (1 :: L) (d :: R))
turnaround_F_two_nil
    (L : List ℕ) : (cfg_F L [2]) [target_tm]⊢⁺ (cfg_B (bumpHead (bumpHead L)) [1])
turnaround_BL_two_nil
    (L : List ℕ) : (cfg_BL L [2]) [target_tm]⊢⁺ (cfg_B (1 :: L) [1])
turnaround_F_five_nil
    (L : List ℕ) : (cfg_F L [5]) [target_tm]⊢⁺ (cfg_B (1 :: bumpHead (bumpHead L)) [1])
turnaround_BL_five_nil
    (L : List ℕ) : (cfg_BL L [5]) [target_tm]⊢⁺ (cfg_B (1 :: 1 :: L) [1])
turnaround_F_three_nil
    (L : List ℕ) : (cfg_F L [3]) [target_tm]⊢⁺ (cfg_B (0 :: bumpHead (bumpHead L)) [1])
turnaround_BL_three_nil
    (L : List ℕ) : (cfg_BL L [3]) [target_tm]⊢⁺ (cfg_B (0 :: 1 :: L) [1])
turnaround_F_three_to_B_three
    (L : List ℕ) : (cfg_F L [3]) [target_tm]⊢⁺ (cfg_B (bumpHead (bumpHead L)) [3])
turnaround_BL_three_to_B_three
    (L : List ℕ) : (cfg_BL L [3]) [target_tm]⊢⁺ (cfg_B (1 :: L) [3])
turnaround_F_five_to_CL_three
    (a : ℕ) (L' : List ℕ) : (cfg_F (a :: L') [5]) [target_tm]⊢⁺ (cfg_CL ((a + 2) :: L') [3])
turnaround_BL_five_to_CL_three
    (L : List ℕ) : (cfg_BL L [5]) [target_tm]⊢⁺ (cfg_CL (1 :: L) [3])
mode_CL_bottom_35_restores_evenPrefixRight35
    (L : List ℕ) (c : ℕ) (hc : c = 3 ∨ c = 5) : ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧ ((cfg_CL L [c]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ EvenPrefixRight35 R'
rule_BL_add_three_all
    (L R : List ℕ) (d k : ℕ) : (cfg_BL L ((3 * k + d) :: R)) [target_tm]⊢* (cfg_BL (List.replicate k 1 ++ L) (d :: R))
rule_F_add_three_all_succ
    (L R : List ℕ) (d k : ℕ) : (cfg_F L ((3 * (k + 1) + d) :: R)) [target_tm]⊢⁺ (cfg_BL (List.replicate k 1 ++ bumpHead (bumpHead L)) (d :: R))
mode_B_pos_three_restores_evenPrefixRight35
    (a₀ : ℕ) (L_tail : List ℕ) : ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧ ((cfg_B ((a₀ + 1) :: L_tail) [3]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ EvenPrefixRight35 R'
turnaround_F_35_restores_evenPrefixRight35
    (L : List ℕ) (c : ℕ) (hc : c = 3 ∨ c = 5) : ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧ ((cfg_F L [c]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ EvenPrefixRight35 R'
turnaround_BL_35_restores_evenPrefixRight35
    (L : List ℕ) (c : ℕ) (hc : c = 3 ∨ c = 5) : ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧ ((cfg_BL L [c]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ EvenPrefixRight35 R'
drain_BL_mod3_one_three_restores_evenPrefixRight35
    (L : List ℕ) (k : ℕ) : ∃ m' L' R', (m' = .CL ∨ m' = .B ∨ m' = .F) ∧ ((cfg_BL L [3 * k + 1, 3]) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ EvenPrefixRight35 R'
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 1 0 0` | 2 | 1 of 2 cells wrong, 16,165 times | `rule_AR_nil`, `counterexample_validStack376_AR_nil_halts` |
| `F> 0 1 1 0 0` | 4 | 1 of 4 cells wrong, 3,407 times | `preimage_F_one_nil_halts`, `counterexample_validStack376_F_one_nil_halts` |
| `B> 1 0 1 1 0 0` | 5 | 1 of 5 cells wrong, 12,766 times | `preimage_BL_one_nil_halts` |
| `F> 0 1 0 1 1 0 0` | 6 | 1 of 6 cells wrong, 6,335 times | `preimage_F_zero_one_nil_halts` |
| `B> 1 0 1 0 1 1 0 0` | 7 | 1 of 7 cells wrong, 6,431 times | `preimage_BL_zero_one_nil_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "Event maps with a counter run-out": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 26180](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L26180): proved to halt together with `1RB1RC_1LC0RF_1LA1LD_0RE0LC_---1LB_1RB0RD`
- [verify/Eqv_v3.v, line 8469](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L8469): proved to halt together with `1RB0LC_1LC0RF_1LA1LD_0RE0LC_---1LB_1RB0RD`

## Wiki and community tracker

- Tracker class: Shift-overflow bouncer counter.
- Newer tracker: A wide shift-overflow bouncer counter.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 57,671,679 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^15.9 steps (trusted).
- DeepMind states a deeper reach (10^32.9).
