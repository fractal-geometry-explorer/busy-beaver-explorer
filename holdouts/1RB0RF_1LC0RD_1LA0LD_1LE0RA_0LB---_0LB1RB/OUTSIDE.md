# What others know about 1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LBHHH_0LB1RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LBHHH_0LB1RB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^8.2 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB`.
>
> Mirrored E1 sibling of `1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC` with 1-step closed
> mode invariant `Inv419` and mod-4 right-stack drain contractions (`br0_mod4_step`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_inv419
    ∃ L R, ((init []) [target_tm]⊢⁺ cfg_BR0 L R) ∧ Inv419 .BR0 L R
br0_peel_step
    (L3 R : List (ℕ × ℕ)) (a24 b2 : ℕ) : ((cfg_BR0 (((((a24 + 1) + 1) + 1) + 1 + 1, b2) :: L3) R) [target_tm]⊢⁺ cfg_BR0 ((a24 + 1, b2) :: L3) (push02 R))
br0_peel_all
    (L3 R : List (ℕ × ℕ)) (a24 b2 k : ℕ) : ((cfg_BR0 ((a24 + 1 + 4 * k, b2) :: L3) R) [target_tm]⊢* cfg_BR0 ((a24 + 1, b2) :: L3) (push02^[k] R))
br0_peel_all_step
    (L3 R : List (ℕ × ℕ)) (a24 b2 k : ℕ) : ((cfg_BR0 ((a24 + 1 + 4 * (k + 1), b2) :: L3) R) [target_tm]⊢⁺ cfg_BR0 ((a24 + 1, b2) :: L3) (push02^[k] (push02 R)))
mode_BR0_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hL : Inv419 .BR0 L R) : ∃ m' L' R', ((cfg_BR0 L R) [target_tm]⊢⁺ evalStackCfg m' R' L') ∧ Inv419 m' L' R'
mode_E00_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hL : Inv419 .E00 L R) : ∃ m' L' R', ((cfg_E00 L R) [target_tm]⊢⁺ evalStackCfg m' R' L') ∧ Inv419 m' L' R'
mode_B10_nil_nonhalting_of_inv
    (R : List (ℕ × ℕ)) (h : Inv419 .B10 [] R) : ∃ R', ((cfg_B10 [] R) [target_tm]⊢⁺ cfg_E00 [(0, 0), (0, 0)] R') ∧ Inv419 .E00 [(0, 0), (0, 0)] R'
br0_mod4_step
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_BR0 ((a + 5, b) :: L) R) [target_tm]⊢⁺ cfg_BR0 ((a + 1, b) :: L) ((0, 2) :: R)
br0_mod4_two_steps
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_BR0 ((a + 9, b) :: L) R) [target_tm]⊢⁺ cfg_BR0 ((a + 1, b) :: L) ((0, 2) :: (0, 2) :: R)
b10_s2_step
    (L R : List (ℕ × ℕ)) : (cfg_B10 L ((0, 2) :: R)) [target_tm]⊢⁺ cfg_B10 ((0, 0) :: (0, 0) :: L) R
b10_s2_two_steps
    (L R : List (ℕ × ℕ)) : (cfg_B10 L ((0, 2) :: (0, 2) :: R)) [target_tm]⊢⁺ cfg_B10 ((0, 0) :: (0, 0) :: (0, 0) :: (0, 0) :: L) R
mode_B10_safe_nonhalting_of_inv
    (L R : List (ℕ × ℕ)) (hSafe : SafeB10_419 R) : ∃ m' L' R', ((cfg_B10 L R) [target_tm]⊢⁺ evalStackCfg m' R' L') ∧ Inv419 m' L' R'
counterexample_inv419_B10_halts
    Inv419 .B10 [(0, 0)] [(0, 0), (0, 0)] ∧ ∃ cfg', ((cfg_B10 [(0, 0)] [(0, 0), (0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_inv419_E00_halts
    Inv419 .E00 [(0, 0)] [(0, 0), (0, 0), (0, 0)] ∧ ∃ cfg', ((cfg_E00 [(0, 0)] [(0, 0), (0, 0), (0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_inv419_BR0_three_halts
    Inv419 .BR0 [(3, 0)] [(0, 0), (0, 0)] ∧ ∃ cfg', ((cfg_BR0 [(3, 0)] [(0, 0), (0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
mode_BR0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_BR0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_E00_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_E00 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_B10_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_B10 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_B10_zero_s0_cons_halts
    (L : List (ℕ × ℕ)) (b2 : ℕ) (hb2 : b2 % 3 = 0) (p : ℕ × ℕ) (R8 : List (ℕ × ℕ)) : ∃ cfg', ((cfg_B10 L ((0, b2) :: p :: R8)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 0 1 B> 0` | 3 | 1 of 3 cells wrong, 19,555,246 times | `mode_B10_zero_s0_cons_halts`, `counterexample_inv419_B10_halts` |
| `1 0 1 0 1 E> 0` | 7 | 1 of 5 cells wrong, 13,032,291 times | `counterexample_inv419_E00_halts` |
| `1 0 1 B> 1 1 1 1 0` | 11 | 1 of 7 cells wrong, 68 times | `counterexample_inv419_BR0_three_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Monotone list.
- Newer tracker: One table, two starts: a three-level list written at one end and read at the other.
- Tracker: simulated to: 4.4e15 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^15.9 steps (trusted).
