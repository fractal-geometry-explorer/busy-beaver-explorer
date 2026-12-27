# What others know about 1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LF_1LC1RF_HHH1LD_0LE0LB_0RA0LA_0RA1RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LF_1LC1RF_HHH1LD_0LE0LB_0RA0LA_0RA1RB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Quadratic / Exponential Stack-Ladder. Their stated simulation reach: 10^273.5 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB`.
>
> In the **Quadratic / Exponential Stack-Ladder** family, the machine enters a 4-mode (`A`, `B`,
> `D`, `F`) single-zero-separated `1`-run digit-stack system (`encLeft1`, `encRight1`) in 1 raw step
> with a non-empty left-stack invariant excluding the empty-`B` halt branch.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_to_B
    (init []) [target_tm]⊢⁺ cfg_B [0] []
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List ℕ), ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a)
b1_zero
    (a : ℕ) (L R : List ℕ) : (cfg_B1 a L 0 R) [target_tm]⊢⁺ (cfg_F ((a + 1) :: L) R)
f1_zero
    (a : ℕ) (L R : List ℕ) : (cfg_F1 a L 0 R) [target_tm]⊢⁺ (cfg_B ((a + 1) :: L) R)
b1_succ
    (a : ℕ) (L : List ℕ) (d : ℕ) (R : List ℕ) : (cfg_B1 a L (d + 1) R) [target_tm]⊢⁺ (cfg_F1 (a + 1) L d R)
f1_succ
    (a : ℕ) (L : List ℕ) (d : ℕ) (R : List ℕ) : (cfg_F1 a L (d + 1) R) [target_tm]⊢⁺ (cfg_B1 (a + 1) L d R)
f_nil
    (L : List ℕ) : (cfg_F L []) [target_tm]⊢⁺ (cfg_B (0 :: L) [])
f_zero
    (L R : List ℕ) : (cfg_F L (0 :: R)) [target_tm]⊢⁺ (cfg_B (0 :: L) R)
f_succ
    (d : ℕ) (L R : List ℕ) : (cfg_F L ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_B1 0 L d R)
ra0_nil_nil
    (L : List ℕ) : (cfg_RA0 [] L []) [target_tm]⊢⁺ (cfg_B (0 :: L) [])
rb1_nil_nil
    (a : ℕ) (L : List ℕ) : (cfg_RB1 [] a L []) [target_tm]⊢⁺ (cfg_F ((a + 1) :: L) [])
rf_false
    (ts : List Bool) (L R : List ℕ) : (cfg_RF (false :: ts) L R) [target_tm]⊢⁺ (cfg_RF ts (1 :: L) R)
ra0_false
    (ts : List Bool) (L R : List ℕ) : (cfg_RA0 (false :: ts) L R) [target_tm]⊢⁺ (cfg_RB1 ts 0 (0 :: L) R)
rb1_false
    (ts : List Bool) (a : ℕ) (L R : List ℕ) : (cfg_RB1 (false :: ts) a L R) [target_tm]⊢⁺ (cfg_RF ts ((a + 3) :: L) R)
rf_true
    (ts : List Bool) (L R : List ℕ) : (cfg_RF (true :: ts) L R) [target_tm]⊢⁺ (cfg_RA0 ts (1 :: L) R)
ra0_true
    (ts : List Bool) (L R : List ℕ) : (cfg_RA0 (true :: ts) L R) [target_tm]⊢⁺ (cfg_RF ts (1 :: 0 :: L) R)
rb1_true
    (ts : List Bool) (a : ℕ) (L R : List ℕ) : (cfg_RB1 (true :: ts) a L R) [target_tm]⊢⁺ (cfg_RA0 ts ((a + 3) :: L) R)
d_ts_nil
    (ts : List Bool) (R : List ℕ) : (cfg_D_ts ts [] R) [target_tm]⊢⁺ (cfg_RA0 ts [] R)
d_ts_zero_nil
    (ts : List Bool) (R : List ℕ) : (cfg_D_ts ts [0] R) [target_tm]⊢⁺ (cfg_D_ts (false :: ts) [] R)
d_ts_zero_zero
    (ts : List Bool) (L R : List ℕ) : (cfg_D_ts ts (0 :: 0 :: L) R) [target_tm]⊢⁺ (cfg_B0_ts (false :: ts) L R)
d_ts_zero_succ
    (c : ℕ) (ts : List Bool) (L R : List ℕ) : (cfg_D_ts ts (0 :: (c + 1) :: L) R) [target_tm]⊢⁺ (cfg_RF (false :: ts) (c :: L) R)
d_ts_one
    (ts : List Bool) (L R : List ℕ) : (cfg_D_ts ts (1 :: L) R) [target_tm]⊢⁺ (cfg_D_ts (false :: ts) L R)
d_ts_two
    (ts : List Bool) (L R : List ℕ) : (cfg_D_ts ts (2 :: L) R) [target_tm]⊢⁺ (cfg_D_ts (true :: ts) L R)
d_ts_three
    (ts : List Bool) (L R : List ℕ) : (cfg_D_ts ts (3 :: L) R) [target_tm]⊢⁺ (cfg_B0_ts (true :: ts) L R)
d_ts_add4
    (b : ℕ) (ts : List Bool) (L R : List ℕ) : (cfg_D_ts ts ((b + 4) :: L) R) [target_tm]⊢⁺ (cfg_RF (true :: ts) (b :: L) R)
b0_ts_nil
    (ts : List Bool) (R : List ℕ) : (cfg_B0_ts ts [] R) [target_tm]⊢⁺ ⟨some C, ⟨0, default, 1 >> 0 >> encToks ts R⟩⟩
b0_ts_zero
    (ts : List Bool) (L R : List ℕ) : (cfg_B0_ts ts (0 :: L) R) [target_tm]⊢⁺ (cfg_D_ts (false :: ts) L R)
b0_ts_one
    (ts : List Bool) (L R : List ℕ) : (cfg_B0_ts ts (1 :: L) R) [target_tm]⊢⁺ (cfg_B0_ts (false :: ts) L R)
b0_ts_add2
    (a : ℕ) (ts : List Bool) (L R : List ℕ) : (cfg_B0_ts ts ((a + 2) :: L) R) [target_tm]⊢⁺ (cfg_RF (false :: ts) (a :: L) R)
a_nil_nil
    (cfg_A [] []) [target_tm]⊢⁺ (cfg_B [0] [])
b_nil_halt
    (R : List ℕ) : (cfg_B [] R) [target_tm]⊢⁺ ⟨some C, ⟨0, default, 1 >> encRight1 R⟩⟩
b_zero_nil
    (L : List ℕ) : (cfg_B (0 :: L) []) [target_tm]⊢⁺ (cfg_D_ts [false] L [])
b_one_nil
    (L : List ℕ) : (cfg_B (1 :: L) []) [target_tm]⊢⁺ (cfg_B0_ts [false] L [])
b_add2_nil
    (a : ℕ) (L : List ℕ) : (cfg_B ((a + 2) :: L) []) [target_tm]⊢⁺ (cfg_RF [false] (a :: L) [])
b1_f1_shift_pair
    (a d : ℕ) (L R : List ℕ) : (cfg_B1 a L (d + 2) R) [target_tm]⊢⁺ (cfg_B1 (a + 2) L d R)
b1_shift_even
    (k : ℕ) : ∀ (a : ℕ) (L R : List ℕ), (cfg_B1 a L (2 * k) R) [target_tm]⊢⁺ (cfg_F ((a + 2 * k + 1) :: L) R)
b1_shift_odd
    (k : ℕ) : ∀ (a : ℕ) (L R : List ℕ), (cfg_B1 a L (2 * k + 1) R) [target_tm]⊢⁺ (cfg_B ((a + 2 * k + 2) :: L) R)
rf_false_run
    (k : ℕ) : ∀ (ts : List Bool) (L R : List ℕ), (cfg_RF (List.replicate k false ++ ts) L R) [target_tm]⊢* (cfg_RF ts (List.replicate k 1 ++ L) R)
d_ts_ones_run
    (k : ℕ) : ∀ (ts : List Bool) (L R : List ℕ), (cfg_D_ts ts (List.replicate k 1 ++ L) R) [target_tm]⊢* (cfg_D_ts (List.replicate k false ++ ts) L R)
b0_ts_ones_run
    (k : ℕ) : ∀ (ts : List Bool) (L R : List ℕ), (cfg_B0_ts ts (List.replicate k 1 ++ L) R) [target_tm]⊢* (cfg_B0_ts (List.replicate k false ++ ts) L R)
b_ones_run_nil_halts
    (k : ℕ) : ∃ cfg_halt, ((cfg_B (1 :: List.replicate k 1) []) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone ∧ ValidStack658 .B (1 :: List.replicate k 1) []
d_zero_one_zero_erodes_and_halts
    ∃ cfg_halt, ((cfg_D [010] []) [target_tm]⊢⁺ cfg_halt) ∧ (step target_tm cfg_halt).isNone ∧ ValidStack658 .D [010] []
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z :: R)))
ra0_nil_cons
    (d : ℕ) (L R : List ℕ) : (cfg_RA0 [] L (d :: R)) [target_tm]⊢⁺ (cfg_B1 0 L d R)
rb1_nil_cons
    (a d : ℕ) (L R : List ℕ) : (cfg_RB1 [] a L (d :: R)) [target_tm]⊢⁺ (cfg_F1 (a + 1) L d R)
a_nil_cons
    (d : ℕ) (R : List ℕ) : (cfg_A [] (d :: R)) [target_tm]⊢⁺ (cfg_B1 0 [] d R)
a_cons_nil
    (a : ℕ) (L : List ℕ) : (cfg_A (a :: L) []) [target_tm]⊢⁺ (cfg_B ((a + 1) :: L) [])
a_cons_cons
    (a d : ℕ) (L R : List ℕ) : (cfg_A (a :: L) (d :: R)) [target_tm]⊢⁺ (cfg_B1 (a + 1) L d R)
b_zero_cons
    (d : ℕ) (L R : List ℕ) : (cfg_B (0 :: L) (d :: R)) [target_tm]⊢⁺ (cfg_D_ts [] L ((d + 2) :: R))
b_one_cons
    (d : ℕ) (L R : List ℕ) : (cfg_B (1 :: L) (d :: R)) [target_tm]⊢⁺ (cfg_B0_ts [] L ((d + 2) :: R))
b_add2_cons
    (a d : ℕ) (L R : List ℕ) : (cfg_B ((a + 2) :: L) (d :: R)) [target_tm]⊢⁺ (cfg_RF [] (a :: L) ((d + 2) :: R))
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 1 1 B> 0` | 4 | 1 of 4 cells wrong, 187,068 times | `b_ones_run_nil_halts` |
| `0 0 1 1 0 1 1 B> 0` | 7 | 1 of 7 cells wrong, 394 times | `b_ones_run_nil_halts` |
| `0 0 1 1 0 1 1 0 1 1 B> 0` | 10 | 1 of 10 cells wrong, 108 times; always the cell 10 to the left | `b_ones_run_nil_halts` |
| `0 0 1 0 1 1 0 1 D> 0 0 0` | 30 | 3 of 10 cells wrong, 10,501 times | `d_zero_one_zero_erodes_and_halts` |
| `0 0 1 1 0 1 1 0 1 1 0 1 1 B> 0` | 13 | 1 of 13 cells wrong, 105 times; always the cell 13 to the left | `b_ones_run_nil_halts` |
| `0 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 B> 0` | 16 | 1 of 16 cells wrong, 102 times; always the cell 16 to the left | `b_ones_run_nil_halts` |
| `0 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 B> 0` | 19 | 1 of 19 cells wrong, 99 times; always the cell 19 to the left | `b_ones_run_nil_halts` |
| `0 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 B> 0` | 22 | 1 of 22 cells wrong, 96 times; always the cell 22 to the left | `b_ones_run_nil_halts` |

23 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Chaotic Bell Class 3.
- Newer tracker: Chaotic. Screened only.
- Tracker: simulated to: 1.9e15 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^1966.0 steps (native).
