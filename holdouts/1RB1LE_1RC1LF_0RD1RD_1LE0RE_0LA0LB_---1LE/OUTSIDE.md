# What others know about 1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_HHH1LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_HHH1LE.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^105.1 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE`.
>
> Mirrored twin of `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD` in the **Unary-Binary
> Bounded Stack Counter** family: a **Base-4 Separator Odometer** with 4^(m+1)-sweep era
> transitions certified via `b_sweep_buffered_carry_chain` and `odom_full_cycle_buffered`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_to_cfg_B
    (init []) [target_tm]⊢⁺ (cfg_B [0] [])
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List ℕ), ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a)
ebf_walk_left
    (k : ℕ) (l : tape) (R : List ℕ) : ((l <+ ([1] ^ (3 * k))) <{{E}} (encRight1 R)) [target_tm]⊢* (l <{{E}} (encRight1 (List.replicate k 1 ++ R)))
e_block_mod0
    (L R₁ : List ℕ) (k : ℕ) : ((((encLeft1 L).cons 0) <+ ([1] ^ (3 * k))) <{{E}} (encRight1 R₁)) [target_tm]⊢* (cfg_E L (List.replicate k 1 ++ R₁))
e_block_mod1
    (L R₁ : List ℕ) (k : ℕ) : ((((encLeft1 L).cons 0) <+ ([1] ^ (3 * k + 1))) <{{E}} (encRight1 R₁)) [target_tm]⊢⁺ (cfg_C (bumpHead L) (List.replicate k 1 ++ R₁))
e_block_mod2
    (L R₁ : List ℕ) (k : ℕ) : (((((encLeft1 L).cons 0) <+ ([1] ^ (3 * k + 2))) <{{E}} (encRight1 R₁)) [target_tm]⊢⁺ (cfg_Halt_F L R₁ k)) ∧ (step target_tm (cfg_Halt_F L R₁ k)).isNone
rule_A_nil
    (L : List ℕ) : (cfg_A L []) [target_tm]⊢⁺ (cfg_B (bumpHead L) [])
rule_A_mod0
    (L R : List ℕ) (k d : ℕ) : (cfg_A ((3 * k) :: L) (d :: R)) [target_tm]⊢⁺ (cfg_C (bumpHead L) (List.replicate k 1 ++ ((d + 1) :: R)))
rule_A_mod1
    (L R : List ℕ) (k d : ℕ) : ((cfg_A ((3 * k + 1) :: L) (d :: R)) [target_tm]⊢⁺ (cfg_Halt_F L ((d + 1) :: R) k)) ∧ (step target_tm (cfg_Halt_F L ((d + 1) :: R) k)).isNone
rule_A_mod2
    (L R : List ℕ) (k d : ℕ) : (cfg_A ((3 * k + 2) :: L) (d :: R)) [target_tm]⊢⁺ (cfg_E L (List.replicate (k + 1) 1 ++ ((d + 1) :: R)))
rule_B_nil
    (L : List ℕ) : (cfg_B L []) [target_tm]⊢⁺ (cfg_C (bumpHead L) [])
rule_B_zero
    (L R : List ℕ) : (cfg_B L (0 :: R)) [target_tm]⊢⁺ (cfg_D (bumpHead (bumpHead L)) R)
rule_B_one_nil
    (L : List ℕ) : (cfg_B L [1]) [target_tm]⊢⁺ (cfg_A (bumpHead (bumpHead L)) [])
rule_B_two_nil
    (L : List ℕ) : (cfg_B L [2]) [target_tm]⊢⁺ (cfg_B (bumpHead (bumpHead L)) [])
rule_B_add_three
    (L R : List ℕ) (d : ℕ) : (cfg_B L ((d + 3) :: R)) [target_tm]⊢⁺ (cfg_C (bumpHead (bumpHead (bumpHead L))) (d :: R))
rule_C_nil_nil
    (cfg_C [] []) [target_tm]⊢⁺ (cfg_D [] [])
rule_C_nil_zero
    (R : List ℕ) : (cfg_C [] (0 :: R)) [target_tm]⊢⁺ (cfg_E [] R)
rule_C_nil_one_nil
    (cfg_C [] [1]) [target_tm]⊢⁺ (cfg_B [] [])
rule_C_add_two
    (L R : List ℕ) (d : ℕ) : (cfg_C L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_C (0 :: L) (d :: R))
rule_D_nil
    (R : List ℕ) : (cfg_D [] R) [target_tm]⊢⁺ (cfg_E [] (bumpHead R))
rule_D_mod0
    (L R : List ℕ) (k : ℕ) : (cfg_D ((3 * k) :: L) R) [target_tm]⊢⁺ (cfg_C (bumpHead L) (List.replicate k 1 ++ bumpHead R))
rule_D_mod1
    (L R : List ℕ) (k : ℕ) : ((cfg_D ((3 * k + 1) :: L) R) [target_tm]⊢⁺ (cfg_Halt_F L (bumpHead R) k)) ∧ (step target_tm (cfg_Halt_F L (bumpHead R) k)).isNone
rule_D_mod2
    (L R : List ℕ) (k : ℕ) : (cfg_D ((3 * k + 2) :: L) R) [target_tm]⊢⁺ (cfg_E L (List.replicate (k + 1) 1 ++ bumpHead R))
rule_E_nil_nil
    (cfg_E [] []) [target_tm]⊢⁺ (cfg_A [] [])
rule_E_mod0
    (L R : List ℕ) (k : ℕ) : (cfg_E ((3 * k) :: L) R) [target_tm]⊢⁺ (cfg_E L (List.replicate k 1 ++ (0 :: R)))
rule_E_mod1
    (L R : List ℕ) (k : ℕ) : (cfg_E ((3 * k + 1) :: L) R) [target_tm]⊢⁺ (cfg_C (bumpHead L) (List.replicate k 1 ++ (0 :: R)))
rule_E_mod2
    (L R : List ℕ) (k : ℕ) : ((cfg_E ((3 * k + 2) :: L) R) [target_tm]⊢⁺ (cfg_Halt_F L (0 :: R) k)) ∧ (step target_tm (cfg_Halt_F L (0 :: R) k)).isNone
rule_C_sub_two_all
    (L R : List ℕ) (d k : ℕ) : (cfg_C L ((2 * k + d) :: R)) [target_tm]⊢* (cfg_C (List.replicate k 0 ++ L) (d :: R))
rule_B_ones_all
    (L R : List ℕ) (a d₂ k : ℕ) : (cfg_B (a :: L) (List.replicate k 1 ++ d₂ :: R)) [target_tm]⊢* (cfg_B ((a + 3 * k) :: L) (d₂ :: R))
eb_ones_sweep
    (R : List ℕ) (d k : ℕ) : (cfg_E [] (List.replicate k 1 ++ d :: R)) [target_tm]⊢⁺ (cfg_B [3 * k] (d :: R))
d_countdown_step
    (k m : ℕ) : (cfg_D [3 * (k + 1) + 2, 3 * m] []) [target_tm]⊢⁺ (cfg_D [3 * k + 2, 3 * (m + 4)] [])
d_countdown_loop
    (k m n : ℕ) : (cfg_D [3 * (k + n) + 2, 3 * m] []) [target_tm]⊢* (cfg_D [3 * k + 2, 3 * (m + 4 * n)] [])
inv0_step_or_e_mod2
    (m : StackMode) (L R : List ℕ) (h : Inv0 m L R) : (m = .E ∧ ∃ k L' d R', L = (3 * k + 2) :: L' ∧ R = d :: R') ∨ ∃ m' L' R', ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ Inv0 m' L' R'
turnaround_B_two_nil_safe
    (k : ℕ) (L' : List ℕ) : (cfg_B ((3 * k) :: L') [2]) [target_tm]⊢⁺ (cfg_E L' (List.replicate (k + 1) 1 ++ [00]))
turnaround_C_mod1_succ_safe
    (k : ℕ) (L' : List ℕ) : (cfg_C ((3 * (k + 1) + 1) :: L') []) [target_tm]⊢⁺ (cfg_E (bumpHead L') (0 :: bumpHead (List.replicate k 1 ++ [00])))
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z :: R)))
rule_A_nil_cons
    (R : List ℕ) (d : ℕ) : (cfg_A [] (d :: R)) [target_tm]⊢⁺ (cfg_E [] ((d + 1) :: R))
a_cons_cons_pre
    (L R : List ℕ) (a d : ℕ) : (cfg_A (a :: L) (d :: R)) [target_tm]⊢⁺ ((((encLeft1 L).cons 0) <+ ([1] ^ (a + 1))) <{{E}} (encRight1 ((d + 1) :: R)))
rule_B_one_cons
    (L R : List ℕ) (d₂ : ℕ) : (cfg_B L (1 :: d₂ :: R)) [target_tm]⊢⁺ (cfg_B (bumpHead (bumpHead (bumpHead L))) (d₂ :: R))
rule_B_two_cons
    (L R : List ℕ) (d₂ : ℕ) : (cfg_B L (2 :: d₂ :: R)) [target_tm]⊢⁺ (cfg_E (bumpHead (bumpHead (bumpHead L))) ((d₂ + 1) :: R))
rule_C_cons_nil
    (L : List ℕ) (a : ℕ) : (cfg_C (a :: L) []) [target_tm]⊢⁺ (cfg_E (a :: L) [0])
rule_C_cons_zero
    (L R : List ℕ) (a : ℕ) : (cfg_C (a :: L) (0 :: R)) [target_tm]⊢⁺ (cfg_B (0 :: a :: L) R)
rule_C_cons_one_nil
    (L : List ℕ) (a : ℕ) : (cfg_C (a :: L) [1]) [target_tm]⊢⁺ (cfg_C (0 :: a :: L) [])
rule_C_one_cons
    (L R : List ℕ) (d₂ : ℕ) : (cfg_C L (1 :: d₂ :: R)) [target_tm]⊢⁺ (cfg_E (0 :: L) ((d₂ + 1) :: R))
d_cons_pre
    (L R : List ℕ) (a : ℕ) : (cfg_D (a :: L) R) [target_tm]⊢⁺ ((((encLeft1 L).cons 0) <+ ([1] ^ (a + 1))) <{{E}} (encRight1 (bumpHead R)))
rule_E_nil_cons
    (R : List ℕ) (d : ℕ) : (cfg_E [] (d :: R)) [target_tm]⊢⁺ (cfg_B [0] (d :: R))
e_cons_pre
    (L R : List ℕ) (a : ℕ) : (cfg_E (a :: L) R) [target_tm]⊢⁺ ((((encLeft1 L).cons 0) <+ ([1] ^ a)) <{{E}} (encRight1 (0 :: R)))
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone)
absorb_zero_B_one_cons
    (L' R' : List ℕ) (d₂ : ℕ) : (cfg_B (0 :: 0 :: L') (1 :: d₂ :: R')) [target_tm]⊢⁺ (cfg_B (3 :: 0 :: L') (d₂ :: R'))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 1 E> 1` | 2 | 1 of 2 cells wrong, 37,492,417 times | `e_block_mod2` |
| `0 1 1 D> 0` | 3 | 1 of 3 cells wrong, 9,480 times | `rule_D_mod1` |
| `0 1 1 A> 0 1` | 5 | 2 of 4 cells wrong, 37,474,425 times | `rule_A_mod1` |
| `0 1 1 1 E> 0` | 4 | 1 of 4 cells wrong, 9,397 times | `rule_E_mod2` |
| `0 1 1 1 1 E> 1` | 5 | 1 of 5 cells wrong, 37,473,564 times | `e_block_mod2` |
| `0 1 1 1 1 1 D> 0` | 6 | 1 of 6 cells wrong, 9,405 times | `rule_D_mod1` |
| `0 1 1 1 1 1 A> 0 1` | 8 | 2 of 7 cells wrong, 37,455,652 times | `rule_A_mod1` |
| `0 1 1 1 1 1 1 E> 0` | 7 | 1 of 7 cells wrong, 9,374 times; always the cell 7 to the left | `rule_E_mod2` |

16 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "Every overflow cycle lands on another block list": already in our reduction. Their families are the last sweeps before the halt, with odd runs at the head. Our Lean overflow laws already cover every run up to 14, which is more.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv.v, line 1576](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv.v#L1576): proved to halt together with `1LB0RC_1LC1RF_0LD1LD_1RE0LE_0RA0RB_---1RE`
- [verify/Eqv_v3.v, line 4617](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L4617): proved to halt together with `1LB1RE_1LC---_0LD1LD_1RE0LE_0RA0RF_1LC1RA`

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 486,539,263 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^262.9 steps (trusted).
