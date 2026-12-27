# What others know about 1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LAHHH.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^8.2 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---`.
>
> A fixed `00`-separator counter sweep (`F`, `B1`, `B0`) featuring full-tape sweeps
> (`f_full_sweep`), Euclidean parity splitting (`Nat.div_add_mod d 2`), an unbounded
> `k`-level odd carry cascade (`odd_cascade_B1`), complete even turnaround
> (`even_turnaround_B1`), and the step-closed structural invariant `ValidStack451`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List ℕ), ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a)
init_reaches_validStack451
    ∃ m L R, ((init []) [target_tm]⊢⁺ evalStackCfg1 m L R) ∧ ValidStack451 m L R
shift_D_1
    (k : ℕ) (l r : tape) : (⟨some D, ⟨1, l, ([1] ^ k) +> r⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢* ⟨some D, ⟨1, ([1] ^ k) +> l, r⟩⟩
shift_E_1
    (k : ℕ) (l r : tape) : ((([1] ^ k) +> l) <{{E}} r) [target_tm]⊢* (l <{{E}} (([1] ^ k) +> r))
f_transfer
    (a : ℕ) (l r : tape) : (⟨some F, ⟨0, (l <+ [00]) <+ ([1] ^ (a + 1)), r⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some F, ⟨0, l, ([1] ^ (a + 1)) +> ([00] +> r)⟩⟩
rule_F_nil
    (R : List ℕ) : (cfg_F [] R) [target_tm]⊢⁺ (cfg_B1 [] R)
rule_B1_nil
    (L : List ℕ) : (cfg_B1 L []) [target_tm]⊢⁺ (cfg_F (0 :: L) [0])
rule_B1_zero_nil
    (L : List ℕ) : (cfg_B1 L [0]) [target_tm]⊢⁺ (cfg_F (2 :: L) [0])
rule_B1_one
    (L R : List ℕ) : (cfg_B1 L (1 :: R)) [target_tm]⊢⁺ (cfg_B0 (bumpHead L) R)
rule_B1_add_two
    (L R : List ℕ) (d : ℕ) : (cfg_B1 L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_B1 (bumpHead L) (d :: bumpHead R))
rule_B0_nil_nil
    (cfg_B0 [] []) [target_tm]⊢⁺ (cfg_F [2] [0])
rule_B0_zero
    (L R : List ℕ) : (cfg_B0 L (0 :: R)) [target_tm]⊢⁺ (cfg_B0 (0 :: L) R)
rule_B0_succ
    (L R : List ℕ) (d : ℕ) : (cfg_B0 L ((d + 1) :: R)) [target_tm]⊢⁺ (cfg_B1 (0 :: L) (d :: bumpHead R))
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z :: R)))
f_full_sweep
    (L R : List ℕ) : (cfg_F L R) [target_tm]⊢⁺ (cfg_B1 [] (sweepList L R))
accel_B1_add_two
    (k d : ℕ) (L R : List ℕ) : (cfg_B1 L ((d + 2 * k) :: R)) [target_tm]⊢* (cfg_B1 (bumpHeadBy k L) (d :: bumpHeadBy k R))
rule_B1_one_succ
    (L R : List ℕ) (d : ℕ) : (cfg_B1 L (1 :: (d + 1) :: R)) [target_tm]⊢⁺ (cfg_B1 (0 :: bumpHead L) (d :: bumpHead R))
odd_carry_B1
    (k d : ℕ) (L R : List ℕ) : (cfg_B1 L ((1 + 2 * k) :: (d + 1) :: R)) [target_tm]⊢⁺ (cfg_B1 (0 :: bumpHead (bumpHeadBy k L)) ((d + k) :: bumpHead R))
even_turnaround_B1
    (k d : ℕ) (L R : List ℕ) : (cfg_B1 L ((0 + 2 * k) :: d :: R)) [target_tm]⊢⁺ (cfg_F ((d + k + 3) :: bumpHeadBy k L) (bumpHead R))
odd_ge3_carry_B1
    (k d : ℕ) (L R : List ℕ) : (cfg_B1 L ((2 * (k + 1) + 1) :: d :: R)) [target_tm]⊢⁺ (cfg_B1 (0 :: bumpHead (bumpHeadBy (k + 1) L)) ((d + k) :: bumpHead R))
bottom_odd_halve_B1
    (k : ℕ) (L : List ℕ) : (cfg_B1 L [2 * (k + 1) + 1, 0]) [target_tm]⊢⁺ (cfg_B1 (0 :: bumpHead (bumpHeadBy (k + 1) L)) [k, 0])
bottom_even_turnaround_B1
    (k : ℕ) (L : List ℕ) : (cfg_B1 L [2 * k, 0]) [target_tm]⊢⁺ (cfg_F ((k + 3) :: bumpHeadBy k L) [0])
mode_F_nonhalting
    (L R : List ℕ) : ∃ m' L' R', ((cfg_F L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R')
mode_B1_nonhalting
    (L R : List ℕ) : ∃ m' L' R', ((cfg_B1 L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R')
mode_B0_pos_right_nonhalting
    (L R : List ℕ) (d : ℕ) : ∃ L' R', ((cfg_B0 L ((d + 1) :: R)) [target_tm]⊢⁺ cfg_B1 L' R') ∧ ValidStack451 .B1 L' R'
b0_zero_run
    (k : ℕ) (L R : List ℕ) : (cfg_B0 L (List.replicate k 0 ++ R)) [target_tm]⊢* cfg_B0 (List.replicate k 0 ++ L) R
b1_one_zeros_halts
    (k : ℕ) (L : List ℕ) : ∃ c, ((cfg_B1 L (1 :: List.replicate k 0)) [target_tm]⊢⁺ c) ∧ (step target_tm c).isNone
b1_one_zero_halts
    (L : List ℕ) : ((cfg_B1 L [10]) [target_tm]⊢⁺ cfg_Halt_B0 0 (bumpHead L)) ∧ (step target_tm (cfg_Halt_B0 0 (bumpHead L))).isNone
b1_halvingBottom_zero_halts
    (m : ℕ) : ∀ L : List ℕ, ValidStack451 .B1 L [halvingBottom m, 0] ∧ ∃ c, ((cfg_B1 L [halvingBottom m, 0]) [target_tm]⊢⁺ c) ∧ (step target_tm c).isNone
counterexample_validStack451_F_1_0_halts
    ValidStack451 .F [1] [0] ∧ ((cfg_F [1] [0]) [target_tm]⊢⁺ cfg_Halt_B0 0 [0]) ∧ (step target_tm (cfg_Halt_B0 0 [0])).isNone
rule_F_cons
    (a : ℕ) (L R : List ℕ) : (cfg_F (a :: L) R) [target_tm]⊢⁺ (cfg_F L (a :: R))
rule_B1_zero_cons
    (L R : List ℕ) (d : ℕ) : (cfg_B1 L (0 :: d :: R)) [target_tm]⊢⁺ (cfg_F ((d + 3) :: L) (bumpHead R))
rule_B0_cons_nil
    (b : ℕ) (L : List ℕ) : ((cfg_B0 (b :: L) []) [target_tm]⊢⁺ (cfg_Halt_B0 b L)) ∧ (step target_tm (cfg_Halt_B0 b L)).isNone
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone)
validStack451_step_closed
    (m : StackMode) (L R : List ℕ) (h : ValidStack451 m L R) : ∃ cfg', ((evalStackCfg1 m L R) [target_tm]⊢⁺ cfg') ∧ ((∃ m' L' R', cfg' = evalStackCfg1 m' L' R' ∧ ValidStack451 m' L' R') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 B> 0 1 1 0 0 0 0 0 0 0 0` | 65 | 1 of 11 cells wrong, 2 times; always the cell 3 to the right | `b1_one_zeros_halts` |
| `1 0 0 1 B> 0 1 0 0 0 0 0 0` | 58 | 2 of 11 cells wrong, 4 times | `rule_B0_cons_nil` |
| `B> 0 1 1 0 0 1 0 0 0 0 0 0 0 0` | 72 | 1 of 13 cells wrong, 2 times; always the cell 6 to the right | `b1_one_zeros_halts`, `b1_one_zero_halts` and others |
| `0 0 0 1 1 F> 0 1 0 0 0 0 0 0 0 0` | 78 | 1 of 14 cells wrong, 4 times | `counterexample_validStack451_F_1_0_halts` |
| `B> 0 1 1 0 0 1 0 0 1 0 0 0 0 0 0 0 0` | 79 | 2 of 16 cells wrong, 5 times | `b1_one_zeros_halts` |
| `B> 0 1 1 0 0 1 0 0 1 0 0 1 0 0 0 0 0 0 0 0` | 86 | 2 of 19 cells wrong, once | `b1_one_zeros_halts` |
| `B> 0 1 1 1 1 1 1 0 0 1 0 0 0 0 0 0 0 0 0 0` | 122 | 1 of 19 cells wrong, 2 times | `b1_halvingBottom_zero_halts` |
| `B> 0 1 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 0 0 0 0 0 0` | 93 | 2 of 22 cells wrong, once | `b1_one_zeros_halts` |

2 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "Small reductions to a two- or three-number orbit": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/CSv2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/CSv2.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Tracker note: Doesn't halt in 1e20 steps
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 4.6e18 steps

## Used here

- DeepMind's map ran here for 671,088,639 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^24.6 steps (trusted).
