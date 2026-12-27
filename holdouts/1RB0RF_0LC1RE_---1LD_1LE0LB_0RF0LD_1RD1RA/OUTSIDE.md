# What others know about 1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RF_0LC1RE_HHH1LD_1LE0LB_0RF0LD_1RD1RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RF_0LC1RE_HHH1LD_1LE0LB_0RF0LD_1RD1RA.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^7,365 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`.
>
> Mixed-separator `(2, 3)` bounded-digit (`d <= 3`) pair-stack counter closed under 2-step
> peel contractions (`ar_peel_step`, `ar_peel_two_steps`, `el_zero_two_steps`). Sibling of
> `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_inv281
    ((init []) [target_tm]⊢⁺ evalStackCfg .BR [(0, 0)] []) ∧ Inv281 .BR [(0, 0)] []
init_reaches_validStack281
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack281 cfg₀
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
mode_D0_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hInv : Inv281 .D0 L R) : ∃ m' L' R', ((cfg_D0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv281 m' L' R'
mode_E0_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hInv : Inv281 .E0 L R) : ∃ m' L' R', ((cfg_E0 L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv281 m' L' R'
mode_BR_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hInv : Inv281 .BR L R) : ∃ m' L' R', ((cfg_BR L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv281 m' L' R'
mode_DR_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hInv : Inv281 .DR L R) : ∃ m' L' R', ((cfg_DR L R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv281 m' L' R'
ar_peel_step
    (d c : ℕ) (L R' : List (ℕ × ℕ)) : ((cfg_AR L ((d + 2, c) :: R')) [target_tm]⊢⁺ cfg_AR ((0, 0) :: L) ((d, c) :: R'))
ar_peel_two_steps
    (d c : ℕ) (L R' : List (ℕ × ℕ)) : ((cfg_AR L ((d + 4, c) :: R')) [target_tm]⊢⁺ cfg_AR ((0, 0) :: (0, 0) :: L) ((d, c) :: R'))
d0_el_zero_two_steps
    (b : ℕ) (L R : List (ℕ × ℕ)) (hb : b % 2 = 0) : ((cfg_D0 ((0, b) :: L) R) [target_tm]⊢⁺ cfg_EL L ((0, 0) :: bumpHead R))
el_zero_two_steps
    (b1 b2 : ℕ) (L R : List (ℕ × ℕ)) (hb1 : b1 % 2 = 0) (hb2 : b2 % 2 = 0) : ((cfg_EL ((0, b1) :: (0, b2) :: L) R) [target_tm]⊢⁺ cfg_EL L ((0, 0) :: (0, 0) :: R))
mode_DL_nil_nonhalting_of_inv
    (R : List (ℕ × ℕ)) : ∃ m' L' R', ((cfg_DL [] R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv281 m' L' R'
mode_DL_succ_nonhalting_of_inv
    (a b : ℕ) (L' R : List (ℕ × ℕ)) (hInv : Inv281 .DL ((a + 1, b) :: L') R) : ∃ m' L'' R', ((cfg_DL ((a + 1, b) :: L') R) [target_tm]⊢⁺ evalStackCfg m' L'' R') ∧ Inv281 m' L'' R'
mode_EL_nil_nonhalting_of_inv
    (R : List (ℕ × ℕ)) : ∃ m' L' R', ((cfg_EL [] R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv281 m' L' R'
mode_EL_zero_nonhalting_of_inv
    (b : ℕ) (L' R : List (ℕ × ℕ)) (hInv : Inv281 .EL ((0, b) :: L') R) : ∃ m' L'' R', ((cfg_EL ((0, b) :: L') R) [target_tm]⊢⁺ evalStackCfg m' L'' R') ∧ Inv281 m' L'' R'
mode_EL_add2_nonhalting_of_inv
    (a b : ℕ) (L' R : List (ℕ × ℕ)) (hInv : Inv281 .EL ((a + 2, b) :: L') R) : ∃ m' L'' R', ((cfg_EL ((a + 2, b) :: L') R) [target_tm]⊢⁺ evalStackCfg m' L'' R') ∧ Inv281 m' L'' R'
validStack281_halt_DL_zero_singleton
    (R : List (ℕ × ℕ)) : ValidStack281 (cfg_DL [(0, 0)] R) ∧ ∃ cfg_halt, ((cfg_DL [(0, 0)] R) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack281_halt_EL_one_singleton
    (R : List (ℕ × ℕ)) : ValidStack281 (cfg_EL [(1, 0)] R) ∧ ∃ cfg_halt, ((cfg_EL [(1, 0)] R) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack281_halt_D0_one_singleton
    (R : List (ℕ × ℕ)) : ValidStack281 (cfg_D0 [(1, 0)] R) ∧ ∃ cfg_halt, ((cfg_D0 [(1, 0)] R) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack281_halt_BR_one_singleton_nil
    ValidStack281 (cfg_BR [(1, 0)] []) ∧ ∃ cfg_halt, ((cfg_BR [(1, 0)] []) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
validStack281_halt_EL_zero_one
    (R : List (ℕ × ℕ)) : ValidStack281 (cfg_EL [(0, 0), (1, 0)] R) ∧ ∃ cfg_halt, ((cfg_EL [(0, 0), (1, 0)] R) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone
ar_closed
    ∀ (d : ℕ) (c : ℕ) (R' L : List (ℕ × ℕ)), ∃ cfg', ((cfg_AR L ((d, c) :: R')) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_D0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_D0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_E0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_E0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_DL_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DL L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_EL_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_EL L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_BR_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_DR_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_DR L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
ar_closed_inv
    ∀ (d : ℕ) (c : ℕ) (R' L : List (ℕ × ℕ)), AllLeftSepZero L → ∃ m' L' R'', ((cfg_AR L ((d, c) :: R')) [target_tm]⊢⁺ evalStackCfg m' L' R'') ∧ Inv281 m' L' R''
mode_DL_zero_cons_nonhalting_of_inv
    (b a2 b2 : ℕ) (L2 R : List (ℕ × ℕ)) (hInv : Inv281 .DL ((0, b) :: (a2, b2) :: L2) R) : ∃ m' L' R', ((cfg_DL ((0, b) :: (a2, b2) :: L2) R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv281 m' L' R'
mode_EL_one_cons_nonhalting_of_inv
    (b a2 b2 : ℕ) (L2 R : List (ℕ × ℕ)) (hInv : Inv281 .EL ((1, b) :: (a2, b2) :: L2) R) : ∃ m' L' R', ((cfg_EL ((1, b) :: (a2, b2) :: L2) R) [target_tm]⊢⁺ evalStackCfg m' L' R') ∧ Inv281 m' L' R'
validStack281_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack281 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack281 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 D> 1` | 2 | 1 of 2 cells wrong, 49,983,909 times | `validStack281_halt_DL_zero_singleton` |
| `0 0 1 E> 1` | 3 | 1 of 3 cells wrong, 15,288 times | `validStack281_halt_EL_one_singleton` |
| `0 0 1 1 B> 0` | 4 | 1 of 4 cells wrong, 2,104 times | `validStack281_halt_BR_one_singleton_nil` |
| `0 0 1 1 D> 0` | 4 | 1 of 4 cells wrong, 15,288 times | `validStack281_halt_D0_one_singleton` |
| `0 0 1 1 0 E> 1` | 5 | 1 of 5 cells wrong, 15,275 times | `validStack281_halt_EL_zero_one` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "A push run starts at a + 3 = 2^m": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 9477](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L9477): proved to halt together with `1LB0RB_0RC1LE_---1RD_1RE0RB_0LF0RD_1LD1LA`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m85](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m85) (2 files name this machine)

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: A 3/2 Bell with several long segments.
- Tracker: simulated to: 1.2e79 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^50,000,000 steps (native).
