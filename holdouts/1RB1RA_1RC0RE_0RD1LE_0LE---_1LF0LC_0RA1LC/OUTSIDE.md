# What others know about 1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_1RC0RE_0RD1LE_0LEHHH_1LF0LC_0RA1LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RA_1RC0RE_0RD1LE_0LEHHH_1LF0LC_0RA1LC.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^31.7 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC`.
>
> Four-mode bounded-digit (`d <= 6`) stack counter closed under `sweep_AR1_cons`,
> `peel_EL1_even`, and `drain_FL1_ones` contractions.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ((init []) [target_tm]⊢⁺ evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
shift_AR
    (u : ℕ) : ∀ (k : ℕ) (L M : List ℕ) (Z : tape), (((([1] ^ k) +> (0 >> enc1 L)) {{A}}> (encM (u :: M) Z)) [target_tm]⊢⁺ ModeBR ((k + u) :: L) M Z)
step_FL_nil
    (c : ℕ) (M : List ℕ) (Z : tape) : (ModeFL [] ((c + 1) :: M) Z) [target_tm]⊢⁺ ModeBR [c + 1] M Z
step_FL_zero
    (L' : List ℕ) (c : ℕ) (M : List ℕ) (Z : tape) : ∃ cfg', ((ModeFL (0 :: L') ((c + 1) :: M) Z) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_FL_one
    (L' : List ℕ) (c : ℕ) (M : List ℕ) (Z : tape) : (ModeFL (1 :: L') ((c + 1) :: M) Z) [target_tm]⊢⁺ ModeFL L' ((c + 4) :: M) Z
step_FL_add_two
    (a : ℕ) (L' : List ℕ) (c : ℕ) (M : List ℕ) (Z : tape) : (ModeFL ((a + 2) :: L') ((c + 1) :: M) Z) [target_tm]⊢⁺ ModeEL (a :: L') ((c + 3) :: M) Z
step_EL_nil
    (c : ℕ) (M : List ℕ) (Z : tape) : (ModeEL [] ((c + 1) :: M) Z) [target_tm]⊢⁺ ModeBR [c + 2] M Z
step_EL_zero
    (L' : List ℕ) (c : ℕ) (M : List ℕ) (Z : tape) : (ModeEL (0 :: L') ((c + 1) :: M) Z) [target_tm]⊢⁺ ModeFL L' (1 :: (c + 1) :: M) Z
step_EL_one
    (L' : List ℕ) (c : ℕ) (M : List ℕ) (Z : tape) : (ModeEL (1 :: L') ((c + 1) :: M) Z) [target_tm]⊢⁺ ModeFL L' (2 :: (c + 1) :: M) Z
step_EL_add_two
    (a : ℕ) (L' : List ℕ) (c : ℕ) (M : List ℕ) (Z : tape) : (ModeEL ((a + 2) :: L') ((c + 1) :: M) Z) [target_tm]⊢⁺ ModeEL (a :: L') (1 :: (c + 1) :: M) Z
step_BR_add_two
    (L : List ℕ) (u : ℕ) (M : List ℕ) (Z : tape) : (ModeBR L ((u + 2) :: M) Z) [target_tm]⊢⁺ ModeFL L (1 :: u :: M) Z
step_BR_zero_succ
    (L : List ℕ) (c : ℕ) (M : List ℕ) (Z : tape) : (ModeBR L (0 :: (c + 1) :: M) Z) [target_tm]⊢⁺ ModeEL (inc1 L) ((c + 1) :: M) Z
step_BR_zero_zero_zero
    (L : List ℕ) (M : List ℕ) (Z : tape) : (ModeBR L (0 :: 0 :: 0 :: M) Z) [target_tm]⊢⁺ ModeFL (inc1 L) (1 :: M) Z
step_BR_zero_zero_succ_halt
    (L : List ℕ) (c : ℕ) (M : List ℕ) (Z : tape) : ∃ cfg', ((ModeBR L (0 :: 0 :: (c + 1) :: M) Z) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
exit_BR_nil
    (L R' : List ℕ) : ∃ cfg', ((ModeBR L [] (0 >> enc1 R')) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
exit_BR_one_nil
    (L R' : List ℕ) : ∃ cfg', ((ModeBR L [1] (0 >> enc1 R')) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
exit_BR_zero_nil
    (L R' : List ℕ) : ∃ cfg', ((ModeBR L [0] (0 >> enc1 R')) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
exit_BR_zero_zero_nil
    (L R' : List ℕ) : ∃ cfg', ((ModeBR L [00] (0 >> enc1 R')) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
sim_el_pop
    ∀ (a : ℕ) (L : List ℕ) (c : ℕ) (M : List ℕ) (Z : tape), (ModeEL (a :: L) ((c + 1) :: M) Z) [target_tm]⊢⁺ ModeFL L (((el_pop a ((c + 1) :: M)).1 + 1) :: (el_pop a ((c + 1) :: M)).2) Z
sim_fl_pop
    (a : ℕ) (L : List ℕ) (c : ℕ) (M : List ℕ) (Z : tape) : (ModeFL ((a + 1) :: L) ((c + 1) :: M) Z) [target_tm]⊢⁺ ModeFL L (((fl_pop a c M).1 + 1) :: (fl_pop a c M).2) Z
sim_step_BR_v
    (M : List ℕ) (v : ℕ) (L : List ℕ) (R' : List ℕ) : match step_BR_v v M with | none => Closes (ModeBR ((v + 1) :: L) M (0 >> enc1 R')) | some (c, R) => (ModeBR ((v + 1) :: L) M (0 >> enc1 R')) [target_tm]⊢⁺ ModeFL L ((c + 1) :: R) (0 >> enc1 R')
close_AR1
    (L R : List ℕ) : ∃ cfg', ((cfg_AR1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
close_EL1
    (L R : List ℕ) : ∃ cfg', ((cfg_EL1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
close_FL1
    (L R : List ℕ) : ∃ cfg', ((cfg_FL1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
close_BR1
    (L R : List ℕ) : ∃ cfg', ((cfg_BR1 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, (evalStackCfg m (x :: z :: L) R) [target_tm]⊢⁺ (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, (evalStackCfg m L (x :: z :: R)) [target_tm]⊢⁺ (evalStackCfg m' (f L) (g z :: R)))
step_BR_one_cons
    (L : List ℕ) (u : ℕ) (M : List ℕ) (Z : tape) : (ModeBR L (1 :: u :: M) Z) [target_tm]⊢⁺ ModeBR ((u + 1) :: L) M Z
sim_step_BR_v_aux
    ∀ (n : ℕ) (M : List ℕ) (v : ℕ) (L : List ℕ) (R' : List ℕ), M.length ≤ n → match step_BR_v v M with | none => Closes (ModeBR ((v + 1) :: L) M (0 >> enc1 R')) | some (c, R) => (ModeBR ((v + 1) :: L) M (0 >> enc1 R')) [target_tm]⊢⁺ ModeFL L ((c + 1) :: R) (0 >> enc1 R')
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 F> 1` | 2 | 1 of 1 cells wrong, 18,754,596 times | `step_FL_zero` |
| `B> 0 0 1` | 2 | 1 of 2 cells wrong, 116 times; always the cell 2 to the right | `step_BR_zero_zero_succ_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: A periodic background with defects.
- Tracker: simulated to: 1.0e17 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^14.2 steps (trusted).
- DeepMind states a deeper reach (10^31.7).
