# What others know about 1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LC_1LC0RD_0LE1LA_HHH1RA_1RF0LA_0RF0RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LC_1LC0RD_0LE1LA_HHH1RA_1RF0LA_0RF0RB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^1,687 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB`,
> a 4-mode asymmetric `(3, 2)`-separator pair-stack (`dSym = 1, sSym = 0`) with mod-3
> separator sweeps.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_inv457
    ((init []) [target_tm]⊢⁺ evalStackCfg .BR_n_n [(0, 0)] []) ∧ Inv457 .BR_n_n [(0, 0)] []
init_reaches_validStack457
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack457 cfg₀
br_00_n_peel_step
    (L : List (ℕ × ℕ)) : ((cfg_BR_00_n L []) [target_tm]⊢⁺ cfg_BR_00_n (bumpHead L) [])
br_00_n_peel_all
    (L : List (ℕ × ℕ)) (k : ℕ) : ((cfg_BR_00_n L []) [target_tm]⊢* cfg_BR_00_n (bumpHead^[k] L) [])
br_00_n_peel_all_step
    (L : List (ℕ × ℕ)) (k : ℕ) : ((cfg_BR_00_n L []) [target_tm]⊢⁺ cfg_BR_00_n (bumpHead^[k] (bumpHead L)) [])
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
mode_BR_n_n_nil_nonhalting_of_inv
    (L : List (ℕ × ℕ)) : ∃ m' L' R', ((cfg_BR_n_n L []) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv457 m' L' R'
mode_BR_n_n_succ_nonhalting_of_inv
    (a b : ℕ) (L R3 : List (ℕ × ℕ)) : ∃ m' L' R', ((cfg_BR_n_n L ((a + 1, b) :: R3)) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv457 m' L' R'
mode_BR_00_n_nil_nonhalting_of_inv
    (L : List (ℕ × ℕ)) : ∃ m' L' R', ((cfg_BR_00_n L []) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv457 m' L' R'
mode_BR_00_n_succ_nonhalting_of_inv
    (a b : ℕ) (L R3 : List (ℕ × ℕ)) : ∃ m' L' R', ((cfg_BR_00_n L ((a + 1, b) :: R3)) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv457 m' L' R'
al_n_n_ge2_s0_step
    (a : ℕ) (L R : List (ℕ × ℕ)) : ((cfg_AL_n_n ((a + 2, 0) :: L) R) [target_tm]⊢⁺ cfg_AL_n_n ((a, 0) :: L) (bumpHead (bumpHead R)))
al_n_n_ge2_s0_two_steps
    (a : ℕ) (L R : List (ℕ × ℕ)) : ((cfg_AL_n_n ((a + 4, 0) :: L) R) [target_tm]⊢⁺ cfg_AL_n_n ((a, 0) :: L) (bumpHead (bumpHead (bumpHead (bumpHead R)))))
al_n_00_ge2_s0_two_steps
    (a : ℕ) (L R : List (ℕ × ℕ)) : ((cfg_AL_n_00 ((a + 4, 0) :: L) R) [target_tm]⊢⁺ cfg_AL_n_n ((a, 0) :: L) ((3, 1) :: R))
br_00_n_nil_two_steps
    (L : List (ℕ × ℕ)) : ((cfg_BR_00_n L []) [target_tm]⊢⁺ cfg_BR_00_n (bumpHead (bumpHead L)) [])
mode_AL_n_n_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) : ∃ m' L' R', ((cfg_AL_n_n L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv457 m' L' R'
mode_AL_n_00_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) : ∃ m' L' R', ((cfg_AL_n_00 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv457 m' L' R'
validStack457_halt_BR_n_n_zero_s0
    (L R3 : List (ℕ × ℕ)) : ValidStack457 (cfg_BR_n_n L ((0, 0) :: R3)) ∧ ∃ cfg', ((cfg_BR_n_n L ((0, 0) :: R3)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack457_halt_BR_n_n_zero_s1
    (L R3 : List (ℕ × ℕ)) : ValidStack457 (cfg_BR_n_n L ((0, 1) :: R3)) ∧ ∃ cfg', ((cfg_BR_n_n L ((0, 1) :: R3)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack457_halt_BR_00_n_zero_s0
    (a b : ℕ) (L' R3 : List (ℕ × ℕ)) : ValidStack457 (cfg_BR_00_n ((a, b) :: L') ((0, 0) :: R3)) ∧ ∃ cfg', ((cfg_BR_00_n ((a, b) :: L') ((0, 0) :: R3)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack457_halt_BR_00_n_zero_s1
    (a b : ℕ) (L' R3 : List (ℕ × ℕ)) : ValidStack457 (cfg_BR_00_n ((a, b) :: L') ((0, 1) :: R3)) ∧ ∃ cfg', ((cfg_BR_00_n ((a, b) :: L') ((0, 1) :: R3)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack457_halt_AL_n_n_nil_zero
    (R3 : List (ℕ × ℕ)) : ValidStack457 (cfg_AL_n_n [] ((0, 0) :: R3)) ∧ ∃ cfg', ((cfg_AL_n_n [] ((0, 0) :: R3)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack457_halt_AL_n_00_push_zero_s1
    (R : List (ℕ × ℕ)) : ValidStack457 (cfg_AL_n_00 [(0, 0), (1, 0)] R) ∧ ∃ cfg', ((cfg_AL_n_00 [(0, 0), (1, 0)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_AL_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AL_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_BR_n_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR_n_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_AL_n_00_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AL_n_00 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_BR_00_n_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR_00_n L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
validStack457_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack457 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack457 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 1 0` | 1 | 1 of 1 cells wrong, 49,980,699 times | `validStack457_halt_BR_n_n_zero_s0`, `validStack457_halt_BR_n_n_zero_s1` and others |
| `A> 0 1 0` | 2 | 1 of 2 cells wrong, 49,966,101 times | `validStack457_halt_AL_n_n_nil_zero` |
| `0 0 1 1 0 A> 1 0` | 19 | 1 of 6 cells wrong, 54 times | `validStack457_halt_AL_n_00_push_zero_s1` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_WordPairs.v, line 86](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_WordPairs.v#L86): `f_spec:  match f c with | Some c' => to_config c -[machine b]->+ to_config c' | None => halts (machine b) (to_config c) end`

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: A 3/2 map (a,b) to (a-2,b+3) with a complete event model, not in Rocq. The open question is whether every state returns.
- Tracker: simulated to: 7.9e79 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^10,000,000 steps (native).
