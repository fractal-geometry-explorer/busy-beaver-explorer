# What others know about 1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_HHH1RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_HHH1RC.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Quadratic / Exponential Stack-Ladder. Their stated simulation reach: 10^32.4 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC`.
>
> E1 sibling of `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC` in the Stack-Ladder family
> (`A`/`AR`/`B`/`C`/`CR`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_to_cfg_B
    (init []) [target_tm]⊢⁺ (cfg_B [0] [])
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List ℕ), ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a)
rule_A_nil
    (L : List ℕ) : (cfg_A L []) [target_tm]⊢⁺ (cfg_B (bumpHead L) [])
rule_AR_nil
    (L : List ℕ) : (cfg_AR L []) [target_tm]⊢⁺ (cfg_C (0 :: L) [])
rule_AR_zero_nil
    (L : List ℕ) : (cfg_AR L [0]) [target_tm]⊢⁺ (cfg_B (0 :: 0 :: L) [])
rule_AR_one_nil
    (L : List ℕ) : (cfg_AR L [1]) [target_tm]⊢⁺ (cfg_AR (0 :: L) [])
rule_AR_add_two
    (L R : List ℕ) (d : ℕ) : (cfg_AR L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_AR (0 :: L) (d :: R))
rule_B_nil
    (R : List ℕ) : (cfg_B [] R) [target_tm]⊢⁺ (cfg_C [] (bumpHead R))
rule_B_zero
    (L R : List ℕ) : (cfg_B (0 :: L) R) [target_tm]⊢⁺ (cfg_CR L (bumpHead R))
rule_B_one_nil
    (R : List ℕ) : ((cfg_B [1] R) [target_tm]⊢⁺ (cfg_Halt_B R)) ∧ (step target_tm (cfg_Halt_B R)).isNone
rule_B_two
    (L R : List ℕ) : (cfg_B (2 :: L) R) [target_tm]⊢⁺ (cfg_C L (0 :: bumpHead (bumpHead R)))
rule_B_add_three
    (L R : List ℕ) (a : ℕ) : (cfg_B ((a + 3) :: L) R) [target_tm]⊢⁺ (cfg_B (0 :: a :: L) (bumpHead R))
rule_C_nil
    (L : List ℕ) : (cfg_C L []) [target_tm]⊢⁺ (cfg_A (bumpHead L) [])
rule_C_zero
    (L R : List ℕ) : (cfg_C L (0 :: R)) [target_tm]⊢⁺ (cfg_C (bumpHead (bumpHead L)) R)
rule_C_one_nil
    (L : List ℕ) : (cfg_C L [1]) [target_tm]⊢⁺ (cfg_B (0 :: bumpHead (bumpHead L)) [])
rule_C_two_nil
    (L : List ℕ) : (cfg_C L [2]) [target_tm]⊢⁺ (cfg_AR (bumpHead (bumpHead L)) [])
rule_C_add_three
    (L R : List ℕ) (d : ℕ) : (cfg_C L ((d + 3) :: R)) [target_tm]⊢⁺ (cfg_AR (bumpHead (bumpHead L)) (d :: R))
rule_CR_nil
    (R : List ℕ) : (cfg_CR [] R) [target_tm]⊢⁺ (cfg_C [] (0 :: R))
rule_CR_zero
    (L R : List ℕ) : (cfg_CR (0 :: L) R) [target_tm]⊢⁺ (cfg_CR L (0 :: R))
rule_CR_one_nil
    (R : List ℕ) : ((cfg_CR [1] R) [target_tm]⊢⁺ (cfg_Halt_CR R)) ∧ (step target_tm (cfg_Halt_CR R)).isNone
rule_CR_two
    (L R : List ℕ) : (cfg_CR (2 :: L) R) [target_tm]⊢⁺ (cfg_C L (0 :: 1 :: R))
rule_CR_add_three
    (L R : List ℕ) (a : ℕ) : (cfg_CR ((a + 3) :: L) R) [target_tm]⊢⁺ (cfg_B (0 :: a :: L) (0 :: R))
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z :: R)))
rule_CR_zeros_all
    (L R : List ℕ) (k : ℕ) : (cfg_CR (List.replicate k 0 ++ L) R) [target_tm]⊢* (cfg_CR L (List.replicate k 0 ++ R))
rule_CR_zeros_all_step
    (L R : List ℕ) (k : ℕ) : (cfg_CR (0 :: (List.replicate k 0 ++ L)) R) [target_tm]⊢⁺ (cfg_CR L (0 :: (List.replicate k 0 ++ R)))
rule_AR_add_two_all
    (L R : List ℕ) (d k : ℕ) : (cfg_AR L ((2 * k + d) :: R)) [target_tm]⊢* (cfg_AR (List.replicate k 0 ++ L) (d :: R))
rule_AR_zeros_all
    (L R : List ℕ) (e k : ℕ) : (cfg_AR L (List.replicate k 0 ++ e :: R)) [target_tm]⊢* (cfg_AR (List.replicate k 0 ++ L) (e :: R))
rule_C_zeros_all
    (L R : List ℕ) (k : ℕ) : (cfg_C L (List.replicate k 0 ++ R)) [target_tm]⊢* (cfg_C ((fun L => bumpHead (bumpHead L))^[k] L) R)
rule_B_add_three_step
    (L R : List ℕ) (a : ℕ) : (cfg_B ((a + 3) :: L) R) [target_tm]⊢⁺ (cfg_CR (a :: L) (bumpHead (bumpHead R)))
rule_CR_add_three_step
    (L R : List ℕ) (a : ℕ) : (cfg_CR ((a + 3) :: L) R) [target_tm]⊢⁺ (cfg_CR (a :: L) (1 :: R))
mode_A_nonhalting
    (L R : List ℕ) : ∃ m' L' R', (cfg_A L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R'
mode_AR_nonhalting
    (L R : List ℕ) : ∃ m' L' R', (cfg_AR L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R'
mode_C_nonhalting
    (L R : List ℕ) : ∃ m' L' R', (cfg_C L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R'
mode_B_safe_nonhalting
    (L R : List ℕ) (hsafe : L ≠ [1]) : ∃ m' L' R', (cfg_B L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R'
mode_CR_safe_nonhalting
    (L R : List ℕ) (hsafe : L ≠ [1]) : ∃ m' L' R', (cfg_CR L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R'
preimage_B_zero_one_nil_halts
    (R : List ℕ) : ∃ cfg', ((cfg_B [01] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
preimage_B_four_nil_halts
    (R : List ℕ) : ∃ cfg', ((cfg_B [4] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
preimage_CR_zero_one_nil_halts
    (R : List ℕ) : ∃ cfg', ((cfg_CR [01] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
preimage_CR_four_nil_halts
    (R : List ℕ) : ∃ cfg', ((cfg_CR [4] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack620_B_one_nil_halts
    ValidStack620 .B [1] [] ∧ ∃ cfg', ((evalStackCfg1 .B [1] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack620_CR_one_nil_halts
    ValidStack620 .CR [1] [0] ∧ ∃ cfg', ((evalStackCfg1 .CR [1] [0]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
rule_A_nil_cons
    (R : List ℕ) (d : ℕ) : (cfg_A [] (d :: R)) [target_tm]⊢⁺ (cfg_AR [] (d :: R))
rule_A_cons_zero_nil
    (L : List ℕ) (a : ℕ) : (cfg_A (a :: L) [0]) [target_tm]⊢⁺ (cfg_B (0 :: (a + 1) :: L) [])
rule_A_cons_zero_cons
    (L R : List ℕ) (a e : ℕ) : (cfg_A (a :: L) (0 :: e :: R)) [target_tm]⊢⁺ (cfg_AR ((a + 1) :: L) (e :: R))
rule_A_cons_one_nil
    (L : List ℕ) (a : ℕ) : (cfg_A (a :: L) [1]) [target_tm]⊢⁺ (cfg_AR ((a + 1) :: L) [])
rule_A_cons_one_cons
    (L R : List ℕ) (a e : ℕ) : (cfg_A (a :: L) (1 :: e :: R)) [target_tm]⊢⁺ (cfg_C (0 :: (a + 1) :: L) (e :: R))
rule_A_cons_add_two
    (L R : List ℕ) (a d : ℕ) : (cfg_A (a :: L) ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_AR ((a + 1) :: L) (d :: R))
rule_AR_zero_cons
    (L R : List ℕ) (e : ℕ) : (cfg_AR L (0 :: e :: R)) [target_tm]⊢⁺ (cfg_AR (0 :: L) (e :: R))
rule_AR_one_cons
    (L R : List ℕ) (e : ℕ) : (cfg_AR L (1 :: e :: R)) [target_tm]⊢⁺ (cfg_C (0 :: 0 :: L) (e :: R))
rule_B_one_cons
    (L R : List ℕ) (b : ℕ) : (cfg_B (1 :: b :: L) R) [target_tm]⊢⁺ (cfg_B ((b + 2) :: L) (bumpHead R))
rule_C_one_cons
    (L R : List ℕ) (e : ℕ) : (cfg_C L (1 :: e :: R)) [target_tm]⊢⁺ (cfg_AR (bumpHead (bumpHead L)) (e :: R))
rule_C_two_cons
    (L R : List ℕ) (e : ℕ) : (cfg_C L (2 :: e :: R)) [target_tm]⊢⁺ (cfg_C (0 :: bumpHead (bumpHead L)) (e :: R))
rule_CR_one_cons
    (L R : List ℕ) (b : ℕ) : (cfg_CR (1 :: b :: L) R) [target_tm]⊢⁺ (cfg_B ((b + 2) :: L) (0 :: R))
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone)
validStack620_step_closed
    (m : StackMode) (L R : List ℕ) (hv : ValidStack620 m L R) : ∃ cfg', ((evalStackCfg1 m L R) [target_tm]⊢⁺ cfg') ∧ ((∃ m' L' R', cfg' = evalStackCfg1 m' L' R' ∧ ValidStack620 m' L' R') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 1 1 B> 0` | 4 | 1 of 4 cells wrong, 3,394 times | `rule_B_one_nil`, `counterexample_validStack620_B_one_nil_halts` |
| `0 0 1 1 0 C> 1` | 5 | 1 of 5 cells wrong, 12,699 times | `rule_CR_one_nil`, `counterexample_validStack620_CR_one_nil_halts` |
| `0 0 1 1 0 1 B> 0` | 6 | 1 of 6 cells wrong, 6,297 times | `preimage_B_zero_one_nil_halts` |
| `0 0 1 1 1 1 1 B> 0` | 11 | 1 of 7 cells wrong, 1,846 times | `preimage_B_four_nil_halts` |
| `0 0 1 1 0 1 0 C> 1` | 7 | 1 of 7 cells wrong, 6,402 times | `preimage_CR_zero_one_nil_halts` |
| `0 0 1 1 1 1 1 0 C> 1` | 12 | 1 of 8 cells wrong, 4,452 times | `preimage_CR_four_nil_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "Event maps with a counter run-out": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/Eqv_v3.v, line 6957](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L6957): proved to halt together with `1RB1RE_1LC0RA_1RA0LD_1LC0LE_0LF0RA_---1RC`

## Wiki and community tracker

- Tracker class: Shift-overflow bouncer counter.
- Newer tracker: Screened only. A sibling of a studied machine.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 48,234,495 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^16.0 steps (trusted).
- DeepMind states a deeper reach (10^32.4).
