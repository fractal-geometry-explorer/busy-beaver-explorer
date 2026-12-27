# What others know about 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LFHHH_1LD1LF.lean](https://github.com/google-deepmind/cryptids/blob/5eb4b21/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LFHHH_1LD1LF.lean) (pull request 108, open at `5eb4b21`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^3.0 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack365
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack365 cfg₀
stepStar_refl
    (c : Cfg (Fin 2) (Fin 6)) : c [target_tm]⊢* c
ar_step_00
    (L R' : List (ℕ × ℕ)) : (cfg_AR_n_n L ((0, 0) :: R')) [target_tm]⊢⁺ cfg_AR_n_n ((0, 0) :: L) R'
ar_drain_00_steps
    (k : ℕ) (L R : List (ℕ × ℕ)) : (cfg_AR_n_n L (List.replicate k (0, 0) ++ R)) [target_tm]⊢* cfg_AR_n_n (List.replicate k (0, 0) ++ L) R
br1_step_00
    (L R' : List (ℕ × ℕ)) : (cfg_BR_1_n L ((0, 0) :: R')) [target_tm]⊢⁺ cfg_BR_1_n ((0, 0) :: L) R'
br1_drain_00_steps
    (k : ℕ) (L R : List (ℕ × ℕ)) : (cfg_BR_1_n L (List.replicate k (0, 0) ++ R)) [target_tm]⊢* cfg_BR_1_n (List.replicate k (0, 0) ++ L) R
el_step_20
    (L' R : List (ℕ × ℕ)) : (cfg_EL_n_n ((2, 0) :: L') R) [target_tm]⊢⁺ cfg_EL_n_n L' ((1, 1) :: R)
el_peel_20_steps
    (k : ℕ) (L R : List (ℕ × ℕ)) : (cfg_EL_n_n (List.replicate k (2, 0) ++ L) R) [target_tm]⊢* cfg_EL_n_n L (List.replicate k (1, 1) ++ R)
inner_AR_step_00
    (L_tail : List (ℕ × ℕ)) (U : List UTok) (Rt : List (ℕ × ℕ)) : (evalInner .AR L_tail U ((0, 0) :: Rt)) [target_tm]⊢⁺ evalInner .AR L_tail (.T0 :: U) Rt
inner_AR_drain_00_steps
    (k : ℕ) (L_tail : List (ℕ × ℕ)) (U : List UTok) (Rt : List (ℕ × ℕ)) : (evalInner .AR L_tail U (List.replicate k (0, 0) ++ Rt)) [target_tm]⊢* evalInner .AR L_tail (List.replicate k .T0 ++ U) Rt
inner_BR1_step_00
    (L_tail : List (ℕ × ℕ)) (U : List UTok) (Rt : List (ℕ × ℕ)) : (evalInner .BR1 L_tail U ((0, 0) :: Rt)) [target_tm]⊢⁺ evalInner .BR1 L_tail (.T0 :: U) Rt
inner_BR1_drain_00_steps
    (k : ℕ) (L_tail : List (ℕ × ℕ)) (U : List UTok) (Rt : List (ℕ × ℕ)) : (evalInner .BR1 L_tail U (List.replicate k (0, 0) ++ Rt)) [target_tm]⊢* evalInner .BR1 L_tail (List.replicate k .T0 ++ U) Rt
inner_BR_step_10
    (L_tail : List (ℕ × ℕ)) (U : List UTok) (Rt : List (ℕ × ℕ)) : (evalInner .BR L_tail U ((1, 0) :: Rt)) [target_tm]⊢⁺ evalInner .BR L_tail (.T1 :: U) Rt
inner_BR_drain_10_steps
    (k : ℕ) (L_tail : List (ℕ × ℕ)) (U : List UTok) (Rt : List (ℕ × ℕ)) : (evalInner .BR L_tail U (List.replicate k (1, 0) ++ Rt)) [target_tm]⊢* evalInner .BR L_tail (List.replicate k .T1 ++ U) Rt
mode_AR_n_n_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AR_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_BR_n_n_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_BR_1_n_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR_1_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_CR_n_n_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CR_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_EL_n_n_non_three_nonhalting
    (L R : List (ℕ × ℕ)) (hL : ∀ b L', L ≠ (3, b) :: L') : ∃ cfg', ((cfg_EL_n_n L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
step_EL_three_to_innerAR
    (b : ℕ) (L' R : List (ℕ × ℕ)) : (cfg_EL_n_n ((3, b) :: L') R) [target_tm]⊢⁺ evalInner .AR L' [.T0, .T2] R
inner_EL_T2_nonhalting
    (L_tail R : List (ℕ × ℕ)) : ∃ cfg', ((evalInner .EL L_tail [.T2] R) [target_tm]⊢⁺ cfg') ∧ ValidStack365 cfg'
mode_EL_three_13_nonhalting
    (b : ℕ) (L' Rt : List (ℕ × ℕ)) : ∃ cfg', ((cfg_EL_n_n ((3, b) :: L') ((1, 3) :: Rt)) [target_tm]⊢⁺ cfg') ∧ ValidStack365 cfg'
counterexample_validStack365_EL_three_nil_halts
    (L' : List (ℕ × ℕ)) : ValidStack365 (cfg_EL_n_n ((3, 0) :: normStackL1 L') []) ∧ ∃ cfg', ((cfg_EL_n_n ((3, 0) :: normStackL1 L') []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack365_EL_three_01_halts
    (L' Rt : List (ℕ × ℕ)) : ValidStack365 (cfg_EL_n_n ((3, 0) :: normStackL1 L') ((0, 1) :: normStackR4 Rt)) ∧ ∃ cfg', ((cfg_EL_n_n ((3, 0) :: normStackL1 L') ((0, 1) :: normStackR4 Rt)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack365_CR_three_nil_halts
    (L' : List (ℕ × ℕ)) : ValidStack365 (cfg_CR_n_n ((3, 0) :: normStackL1 L') []) ∧ ∃ cfg', ((cfg_CR_n_n ((3, 0) :: normStackL1 L') []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack365_BR_two_nil_halts
    (L' : List (ℕ × ℕ)) : ValidStack365 (cfg_BR_n_n ((2, 0) :: normStackL1 L') []) ∧ ∃ cfg', ((cfg_BR_n_n ((2, 0) :: normStackL1 L') []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack365_EL_one_one_nil_halts
    (L' : List (ℕ × ℕ)) : ValidStack365 (cfg_EL_n_n ((1, 0) :: (1, 0) :: normStackL1 L') []) ∧ (∀ b L'', ((1, 0) :: (1, 0) :: normStackL1 L') ≠ (3, b) :: L'') ∧ ∃ cfg', ((cfg_EL_n_n ((1, 0) :: (1, 0) :: normStackL1 L') []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
validStack365_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack365 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack365 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 0 0 0 E> 0 0 1 1` | 20 | 1 of 7 cells wrong, 1,432,699 times; always the cell 3 to the right | `counterexample_validStack365_EL_three_01_halts` |
| `1 0 0 0 B> 0 0 0 0 0` | 26 | 2 of 8 cells wrong, 2 times | `counterexample_validStack365_BR_two_nil_halts` |
| `1 0 0 0 0 C> 0 0 0 0` | 25 | 2 of 8 cells wrong, 2 times | `counterexample_validStack365_CR_three_nil_halts` |
| `1 0 0 0 E> 0 0 0 0 0` | 22 | 1 of 8 cells wrong, 1,432,700 times | `counterexample_validStack365_EL_three_nil_halts` |
| `1 0 0 1 0 E> 0 0 0 0` | 27 | 2 of 8 cells wrong, 7,034 times | `counterexample_validStack365_EL_one_one_nil_halts` |

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "The long unit never runs out": shows that form alone cannot prove it. These are DeepMind's own counterexamples: tapes inside the set of tapes they reason with that do halt. So the form of the tape alone cannot prove this condition; a proof has to use the sizes that occur in the run. Their five shapes are the last unit with 3, 2 or 1 1 left, which is what `halt_needs_short` excludes.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 20820](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L20820): proved to halt together with `1LB1LA_0LC0RD_1RD0LF_0RE0RC_1RB1RD_1LA---`

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: A list of digits between periodic blocks.
- Tracker: simulated to: 3.7e12 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^10.5 steps (trusted).
