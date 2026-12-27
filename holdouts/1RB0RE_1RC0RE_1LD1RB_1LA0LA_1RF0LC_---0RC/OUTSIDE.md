# What others know about 1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_HHH0RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_HHH0RC.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: 2nd-Order Stride-k Digit-Stack.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC`.
>
> In the **2nd-Order Stride-k Digit-Stack** family, the machine enters a 4-mode (`BR`, `D`, `AR`, `B`)
> single-zero-separated `1`-run digit-stack system (`encLeft1`, `encRight1`) in 1 raw step, closed
> under modular sweep transitions.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
init_reaches_stack
    (init []) [target_tm]⊢⁺ (cfg_BR [0] [])
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List ℕ), ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a)
init_reaches_validStack6
    ((init []) [target_tm]⊢⁺ (cfg_BR [0] [10])) ∧ ValidStack6 .BR [0] [10]
rule_D_nil
    (R : List ℕ) : (cfg_D [] R) [target_tm]⊢⁺ (cfg_BR [0] (bumpHead R))
rule_D_zero
    (L R : List ℕ) : (cfg_D (0 :: L) R) [target_tm]⊢⁺ (cfg_D L (0 :: R))
rule_D_succ
    (a : ℕ) (L R : List ℕ) : (cfg_D ((a + 1) :: L) R) [target_tm]⊢⁺ (cfg_AR (a :: L) (bumpHead (bumpHead R)))
rule_B_nil
    (cfg_B [] []) [target_tm]⊢⁺ (cfg_B [0] [0])
rule_B_zero_nil
    (L : List ℕ) : (cfg_B (0 :: L) []) [target_tm]⊢⁺ (cfg_BR (bumpHead L) [10])
rule_B_succ_nil
    (a : ℕ) (L : List ℕ) : (cfg_B ((a + 1) :: L) []) [target_tm]⊢⁺ (cfg_AR (a :: L) [00])
rule_B_zero
    (L R : List ℕ) : (cfg_B L (0 :: R)) [target_tm]⊢⁺ (cfg_B (bumpHead (bumpHead L)) R)
rule_B_succ
    (d : ℕ) (L R : List ℕ) : (cfg_B L ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead L)) (d :: R))
rule_BR_nil
    (cfg_BR [] []) [target_tm]⊢⁺ (cfg_B [0] [0])
rule_BR_zero_nil
    (L : List ℕ) : (cfg_BR (0 :: L) []) [target_tm]⊢⁺ (cfg_BR (bumpHead L) [10])
rule_BR_succ_nil
    (a : ℕ) (L : List ℕ) : (cfg_BR ((a + 1) :: L) []) [target_tm]⊢⁺ (cfg_AR (a :: L) [00])
rule_BR_zero_halt
    (L : List ℕ) : ∃ cfg', ((cfg_BR L [0]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
rule_BR_zero_zero
    (L R : List ℕ) : (cfg_BR L (0 :: 0 :: R)) [target_tm]⊢⁺ (cfg_D (0 :: L) (bumpHead R))
rule_BR_zero_one
    (L R : List ℕ) : (cfg_BR L (0 :: 1 :: R)) [target_tm]⊢⁺ (cfg_B (0 :: 0 :: L) R)
rule_BR_zero_add_two
    (d : ℕ) (L R : List ℕ) : (cfg_BR L (0 :: (d + 2) :: R)) [target_tm]⊢⁺ (cfg_BR (0 :: 0 :: L) (d :: R))
rule_BR_nil_succ
    (d : ℕ) (R : List ℕ) : (cfg_BR [] ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_AR [1] (0 :: d :: R))
rule_BR_zero_one_top
    (L R : List ℕ) : (cfg_BR (0 :: L) (1 :: R)) [target_tm]⊢⁺ (cfg_AR (bumpHead (bumpHead L)) (0 :: bumpHead R))
rule_BR_zero_add_two_top
    (d : ℕ) (L R : List ℕ) : (cfg_BR (0 :: L) ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_B (bumpHead L) (0 :: d :: R))
rule_BR_one_succ
    (d : ℕ) (L R : List ℕ) : (cfg_BR (1 :: L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead L) (1 :: d :: R))
rule_BR_add_two_succ
    (a d : ℕ) (L R : List ℕ) : (cfg_BR ((a + 2) :: L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_D (0 :: a :: L) (d :: R))
rule_AR_nil
    (L : List ℕ) : (cfg_AR L []) [target_tm]⊢⁺ (cfg_BR (bumpHead L) [])
rule_AR_zero_halt
    (L : List ℕ) : ∃ cfg', ((cfg_AR L [0]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
rule_AR_zero_zero
    (L R : List ℕ) : (cfg_AR L (0 :: 0 :: R)) [target_tm]⊢⁺ (cfg_D (0 :: L) (bumpHead R))
rule_AR_zero_one
    (L R : List ℕ) : (cfg_AR L (0 :: 1 :: R)) [target_tm]⊢⁺ (cfg_B (0 :: 0 :: L) R)
rule_AR_zero_add_two
    (d : ℕ) (L R : List ℕ) : (cfg_AR L (0 :: (d + 2) :: R)) [target_tm]⊢⁺ (cfg_BR (0 :: 0 :: L) (d :: R))
rule_AR_nil_succ
    (d : ℕ) (R : List ℕ) : (cfg_AR [] ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_AR [1] (0 :: d :: R))
rule_AR_zero_one_top
    (L R : List ℕ) : (cfg_AR (0 :: L) (1 :: R)) [target_tm]⊢⁺ (cfg_AR (bumpHead (bumpHead L)) (0 :: bumpHead R))
rule_AR_zero_add_two_top
    (d : ℕ) (L R : List ℕ) : (cfg_AR (0 :: L) ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_B (bumpHead L) (0 :: d :: R))
rule_AR_one_succ
    (d : ℕ) (L R : List ℕ) : (cfg_AR (1 :: L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead L) (1 :: d :: R))
rule_AR_add_two_succ
    (a d : ℕ) (L R : List ℕ) : (cfg_AR ((a + 2) :: L) ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_D (0 :: a :: L) (d :: R))
rule_D_zeros_plus
    (L R : List ℕ) (k : ℕ) : (cfg_D (List.replicate (k + 1) 0 ++ L) R) [target_tm]⊢⁺ (cfg_D L (List.replicate (k + 1) 0 ++ R))
rule_B_zeros_plus
    (L R : List ℕ) (k : ℕ) : (cfg_B L (List.replicate (k + 1) 0 ++ R)) [target_tm]⊢⁺ (cfg_B ((bumpHead ∘ bumpHead)^[k + 1] L) R)
rule_D_peel_three_step
    (L R : List ℕ) (a d : ℕ) : (cfg_D ((a + 3) :: L) (d :: R)) [target_tm]⊢⁺ (cfg_D (a :: L) (0 :: (d + 1) :: R))
rule_D_peel_three_all
    (L R : List ℕ) (a k : ℕ) : (cfg_D ((a + 3 * (k + 1)) :: L) (0 :: R)) [target_tm]⊢⁺ (cfg_D (a :: L) (0 :: (List.replicate (k + 1) 1 ++ R)))
rule_BR_one_zeros_all
    (L R : List ℕ) (k : ℕ) : (cfg_BR (1 :: (List.replicate (k + 1) 0 ++ L)) (1 :: R)) [target_tm]⊢⁺ (cfg_BR (1 :: L) (1 :: (List.replicate (k + 1) 0 ++ R)))
turnaround_B_succ_nil
    (L : List ℕ) (a : ℕ) : (cfg_B ((a + 1) :: L) []) [target_tm]⊢⁺ (cfg_D (0 :: a :: L) [0])
validStack6_step_D
    (L R : List ℕ) : ∃ m' L' R', ((cfg_D L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ ValidStack6 m' L' R'
validStack6_step_B
    (L R : List ℕ) (hv : L ≠ []) : ∃ m' L' R', ((cfg_B L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ ValidStack6 m' L' R'
validStack6_step_BR
    (L R : List ℕ) (hL : L ≠ []) (hR : R ≠ []) : R = [0] ∨ ∃ m' L' R', ((cfg_BR L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ ValidStack6 m' L' R'
validStack6_step_AR
    (L R : List ℕ) (hL : L ≠ []) (hR : R ≠ []) : R = [0] ∨ ∃ m' L' R', ((cfg_AR L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ ValidStack6 m' L' R'
d_peel_three_mod0
    (L R : List ℕ) (k : ℕ) : ((cfg_D ((3 * (k + 1)) :: L) (0 :: R)) [target_tm]⊢⁺ (cfg_D L (0 :: 0 :: (List.replicate (k + 1) 1 ++ R)))) ∧ ValidStack6 .D L (0 :: 0 :: (List.replicate (k + 1) 1 ++ R))
d_peel_three_mod1
    (L R : List ℕ) (k : ℕ) : ((cfg_D ((1 + 3 * (k + 1)) :: L) (0 :: R)) [target_tm]⊢⁺ (cfg_B (bumpHead L) (0 :: 0 :: (List.replicate (k + 1) 1 ++ R)))) ∧ ValidStack6 .B (bumpHead L) (0 :: 0 :: (List.replicate (k + 1) 1 ++ R))
d_peel_three_mod2
    (L R : List ℕ) (k : ℕ) : ((cfg_D ((2 + 3 * (k + 1)) :: L) (0 :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead L) (1 :: 1 :: (List.replicate (k + 1) 1 ++ R)))) ∧ ValidStack6 .BR (bumpHead L) (1 :: 1 :: (List.replicate (k + 1) 1 ++ R))
rule_B_one_pair_step
    (L R : List ℕ) : (cfg_B L (1 :: 1 :: R)) [target_tm]⊢⁺ (cfg_B (0 :: 0 :: bumpHead (bumpHead L)) R)
rule_B_one_pairs_plus
    (L R : List ℕ) (k : ℕ) : ((cfg_B L (List.replicate (2 * (k + 1)) 1 ++ R)) [target_tm]⊢⁺ (cfg_B ((fun s => 0 :: 0 :: bumpHead (bumpHead s))^[k + 1] L) R)) ∧ ValidStack6 .B ((fun s => 0 :: 0 :: bumpHead (bumpHead s))^[k + 1] L) R
turnaround_D_nil_zero_zero
    (R : List ℕ) : ((cfg_D [] (0 :: 0 :: R)) [target_tm]⊢⁺ (cfg_B [001] R)) ∧ ValidStack6 .B [001] R
turnaround_D_nil_succ
    (R : List ℕ) (d : ℕ) : ((cfg_D [] ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_B [2] (d :: R))) ∧ ValidStack6 .B [2] (d :: R)
full_sweep_D_six_mul_to_B
    (R : List ℕ) (m : ℕ) : ((cfg_D [6 * (m + 1)] (0 :: R)) [target_tm]⊢⁺ (cfg_B ((fun s => 0 :: 0 :: bumpHead (bumpHead s))^[m + 1] [001]) R)) ∧ ValidStack6 .B ((fun s => 0 :: 0 :: bumpHead (bumpHead s))^[m + 1] [001]) R
validStack6_halt_BR_zero
    (a : ℕ) (L' : List ℕ) : ValidStack6 .BR (a :: L') [0] ∧ ∃ cfg_halt, ((cfg_BR (a :: L') [0]) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack6_halt_AR_zero
    (a : ℕ) (L' : List ℕ) : ValidStack6 .AR (a :: L') [0] ∧ ∃ cfg_halt, ((cfg_AR (a :: L') [0]) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack6_halt_B_one
    (a : ℕ) (L' : List ℕ) : ValidStack6 .B (a :: L') [1] ∧ ∃ cfg_halt, ((cfg_B (a :: L') [1]) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack6_halt_B_zero_one
    (a : ℕ) (L' : List ℕ) : ValidStack6 .B (a :: L') [01] ∧ ∃ cfg_halt, ((cfg_B (a :: L') [01]) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack6_halt_BR_zero_two
    (a : ℕ) (L' : List ℕ) : ValidStack6 .BR (a :: L') [0, 2] ∧ ∃ cfg_halt, ((cfg_BR (a :: L') [0, 2]) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack6_halt_AR_zero_two
    (a : ℕ) (L' : List ℕ) : ValidStack6 .AR (a :: L') [0, 2] ∧ ∃ cfg_halt, ((cfg_AR (a :: L') [0, 2]) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z :: R)))
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone)
validStack6_step_closed
    (m : StackMode) (L R : List ℕ) (hv : ValidStack6 m L R) : ((m = .BR ∨ m = .AR) ∧ R = [0]) ∨ ∃ m' L' R', ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ ValidStack6 m' L' R'
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 1 0 0` | 2 | 1 of 2 cells wrong, 16,242,620 times; always the cell 2 to the right | `rule_AR_zero_halt`, `validStack6_halt_AR_zero` |
| `B> 1 0 0` | 2 | 1 of 2 cells wrong, 12,979,915 times | `rule_BR_zero_halt`, `validStack6_halt_BR_zero` |
| `B> 0 1 1 0 0` | 4 | 1 of 4 cells wrong, 6,514,762 times | `validStack6_halt_B_one` |
| `A> 1 0 1 1 1 0 0` | 6 | 1 of 6 cells wrong, 9,594 times | `validStack6_halt_AR_zero_two` |
| `B> 0 1 0 1 1 0 0` | 6 | 1 of 6 cells wrong, 3,117,826 times | `validStack6_halt_B_zero_one` |
| `B> 1 0 1 1 1 0 0` | 6 | 1 of 6 cells wrong, 263,258 times; always the cell 6 to the right | `validStack6_halt_BR_zero_two` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "The head never comes back to the right end": already in our reduction. All shapes stand at the right end of the tape, as our theorem says they must. How deep the trips go is not in them.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/RWL_mod_v5.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWL_mod_v5.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Spaghetti.
- Newer tracker: Tangled, chaotic tape. No structure that helps a proof yet.
- Tracker: simulated to: 1.0e11 steps

## Used here

- DeepMind's map ran here for 34,603,007 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.4 steps (trusted).
