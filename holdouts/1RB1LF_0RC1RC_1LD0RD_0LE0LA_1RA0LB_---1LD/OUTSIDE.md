# What others know about 1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_HHH1LD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_HHH1LD.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^126.8 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD`.
>
> In the **Unary-Binary Bounded Stack Counter** family, this machine implements a **Base-4
> Separator Odometer** over digit blocks q_i in {[0], [2], [0, 2], [3]} admitting a
> 4^(m+1)-sweep era map `[a_0, ..., a_m] |-> [a_0 - 9, a_1 - 24, ..., a_m - 6*4^m,
> 6*4^(m+1) + 3]` certified via buffered carry propagation (`odom_full_cycle_buffered`).
> Mirrored twin of `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_to_cfg_B
    (init []) [target_tm]⊢⁺ (cfg_B [0] [])
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List ℕ), ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a)
daf_walk_left
    (k : ℕ) (l : tape) (R : List ℕ) : ((l <+ ([1] ^ (3 * k))) <{{D}} (encRight1 R)) [target_tm]⊢* (l <{{D}} (encRight1 (List.replicate k 1 ++ R)))
d_block_mod0
    (L R₁ : List ℕ) (k : ℕ) : ((((encLeft1 L).cons 0) <+ ([1] ^ (3 * k))) <{{D}} (encRight1 R₁)) [target_tm]⊢* (cfg_D L (List.replicate k 1 ++ R₁))
d_block_mod1
    (L R₁ : List ℕ) (k : ℕ) : ((((encLeft1 L).cons 0) <+ ([1] ^ (3 * k + 1))) <{{D}} (encRight1 R₁)) [target_tm]⊢⁺ (cfg_B (bumpHead L) (List.replicate k 1 ++ R₁))
d_block_mod2
    (L R₁ : List ℕ) (k : ℕ) : (((((encLeft1 L).cons 0) <+ ([1] ^ (3 * k + 2))) <{{D}} (encRight1 R₁)) [target_tm]⊢⁺ (cfg_Halt_F L R₁ k)) ∧ (step target_tm (cfg_Halt_F L R₁ k)).isNone
rule_A_nil
    (L : List ℕ) : (cfg_A L []) [target_tm]⊢⁺ (cfg_B (bumpHead L) [])
rule_A_zero
    (L R : List ℕ) : (cfg_A L (0 :: R)) [target_tm]⊢⁺ (cfg_C (bumpHead (bumpHead L)) R)
rule_A_one_nil
    (L : List ℕ) : (cfg_A L [1]) [target_tm]⊢⁺ (cfg_E (bumpHead (bumpHead L)) [])
rule_A_two_nil
    (L : List ℕ) : (cfg_A L [2]) [target_tm]⊢⁺ (cfg_A (bumpHead (bumpHead L)) [])
rule_A_add_three
    (L R : List ℕ) (d : ℕ) : (cfg_A L ((d + 3) :: R)) [target_tm]⊢⁺ (cfg_B (bumpHead (bumpHead (bumpHead L))) (d :: R))
rule_B_nil_nil
    (cfg_B [] []) [target_tm]⊢⁺ (cfg_C [] [])
rule_B_nil_zero
    (R : List ℕ) : (cfg_B [] (0 :: R)) [target_tm]⊢⁺ (cfg_D [] R)
rule_B_nil_one_nil
    (cfg_B [] [1]) [target_tm]⊢⁺ (cfg_A [] [])
rule_B_add_two
    (L R : List ℕ) (d : ℕ) : (cfg_B L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_B (0 :: L) (d :: R))
rule_C_nil
    (R : List ℕ) : (cfg_C [] R) [target_tm]⊢⁺ (cfg_D [] (bumpHead R))
rule_C_mod0
    (L R : List ℕ) (k : ℕ) : (cfg_C ((3 * k) :: L) R) [target_tm]⊢⁺ (cfg_B (bumpHead L) (List.replicate k 1 ++ bumpHead R))
rule_C_mod1
    (L R : List ℕ) (k : ℕ) : ((cfg_C ((3 * k + 1) :: L) R) [target_tm]⊢⁺ (cfg_Halt_F L (bumpHead R) k)) ∧ (step target_tm (cfg_Halt_F L (bumpHead R) k)).isNone
rule_C_mod2
    (L R : List ℕ) (k : ℕ) : (cfg_C ((3 * k + 2) :: L) R) [target_tm]⊢⁺ (cfg_D L (List.replicate (k + 1) 1 ++ bumpHead R))
rule_D_nil_nil
    (cfg_D [] []) [target_tm]⊢⁺ (cfg_E [] [])
rule_D_zero_nil
    (L : List ℕ) : (cfg_D (0 :: L) []) [target_tm]⊢⁺ (cfg_B L [])
rule_D_succ_nil
    (L : List ℕ) (a : ℕ) : (cfg_D ((a + 1) :: L) []) [target_tm]⊢⁺ (cfg_C (a :: L) [])
rule_D_mod0
    (L R : List ℕ) (k d : ℕ) : (cfg_D ((3 * k) :: L) (d :: R)) [target_tm]⊢⁺ (cfg_D L (List.replicate k 1 ++ (0 :: d :: R)))
rule_D_mod1
    (L R : List ℕ) (k d : ℕ) : (cfg_D ((3 * k + 1) :: L) (d :: R)) [target_tm]⊢⁺ (cfg_B (bumpHead L) (List.replicate k 1 ++ (0 :: d :: R)))
rule_D_mod2
    (L R : List ℕ) (k d : ℕ) : ((cfg_D ((3 * k + 2) :: L) (d :: R)) [target_tm]⊢⁺ (cfg_Halt_F L (0 :: d :: R) k)) ∧ (step target_tm (cfg_Halt_F L (0 :: d :: R) k)).isNone
rule_E_nil
    (L : List ℕ) : (cfg_E L []) [target_tm]⊢⁺ (cfg_A (bumpHead L) [])
rule_E_mod0
    (L R : List ℕ) (k d : ℕ) : (cfg_E ((3 * k) :: L) (d :: R)) [target_tm]⊢⁺ (cfg_B (bumpHead L) (List.replicate k 1 ++ ((d + 1) :: R)))
rule_E_mod1
    (L R : List ℕ) (k d : ℕ) : ((cfg_E ((3 * k + 1) :: L) (d :: R)) [target_tm]⊢⁺ (cfg_Halt_F L ((d + 1) :: R) k)) ∧ (step target_tm (cfg_Halt_F L ((d + 1) :: R) k)).isNone
rule_E_mod2
    (L R : List ℕ) (k d : ℕ) : (cfg_E ((3 * k + 2) :: L) (d :: R)) [target_tm]⊢⁺ (cfg_D L (List.replicate (k + 1) 1 ++ ((d + 1) :: R)))
rule_B_sub_two_all
    (L R : List ℕ) (d k : ℕ) : (cfg_B L ((2 * k + d) :: R)) [target_tm]⊢* (cfg_B (List.replicate k 0 ++ L) (d :: R))
rule_A_ones_all
    (L R : List ℕ) (a d₂ k : ℕ) : (cfg_A (a :: L) (List.replicate k 1 ++ d₂ :: R)) [target_tm]⊢* (cfg_A ((a + 3 * k) :: L) (d₂ :: R))
da_ones_sweep
    (R : List ℕ) (d k : ℕ) : (cfg_D [] (List.replicate k 1 ++ d :: R)) [target_tm]⊢⁺ (cfg_A [3 * k] (d :: R))
c_countdown_step
    (k m : ℕ) : (cfg_C [3 * (k + 1) + 2, 3 * m] []) [target_tm]⊢⁺ (cfg_C [3 * k + 2, 3 * (m + 4)] [])
c_countdown_loop
    (k m n : ℕ) : (cfg_C [3 * (k + n) + 2, 3 * m] []) [target_tm]⊢* (cfg_C [3 * k + 2, 3 * (m + 4 * n)] [])
inv0_step_or_d_mod2
    (m : StackMode) (L R : List ℕ) (h : Inv0 m L R) : (m = .D ∧ ∃ k L' d R', L = (3 * k + 2) :: L' ∧ R = d :: R') ∨ ∃ m' L' R', ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ Inv0 m' L' R'
turnaround_A_two_nil_safe
    (k : ℕ) (L' : List ℕ) : (cfg_A ((3 * k) :: L') [2]) [target_tm]⊢⁺ (cfg_D L' (List.replicate (k + 1) 1 ++ [00]))
turnaround_B_mod1_succ_safe
    (k : ℕ) (L' : List ℕ) : (cfg_B ((3 * (k + 1) + 1) :: L') []) [target_tm]⊢⁺ (cfg_D (bumpHead L') (0 :: bumpHead (List.replicate k 1 ++ [00])))
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z :: R)))
rule_A_one_cons
    (L R : List ℕ) (d₂ : ℕ) : (cfg_A L (1 :: d₂ :: R)) [target_tm]⊢⁺ (cfg_A (bumpHead (bumpHead (bumpHead L))) (d₂ :: R))
rule_A_two_cons
    (L R : List ℕ) (d₂ : ℕ) : (cfg_A L (2 :: d₂ :: R)) [target_tm]⊢⁺ (cfg_D (bumpHead (bumpHead (bumpHead L))) ((d₂ + 1) :: R))
rule_B_cons_nil
    (L : List ℕ) (a : ℕ) : (cfg_B (a :: L) []) [target_tm]⊢⁺ (cfg_D (a :: L) [0])
rule_B_cons_zero
    (L R : List ℕ) (a : ℕ) : (cfg_B (a :: L) (0 :: R)) [target_tm]⊢⁺ (cfg_A (0 :: a :: L) R)
rule_B_cons_one_nil
    (L : List ℕ) (a : ℕ) : (cfg_B (a :: L) [1]) [target_tm]⊢⁺ (cfg_B (0 :: a :: L) [])
rule_B_one_cons
    (L R : List ℕ) (d₂ : ℕ) : (cfg_B L (1 :: d₂ :: R)) [target_tm]⊢⁺ (cfg_D (0 :: L) ((d₂ + 1) :: R))
c_cons_pre
    (L R : List ℕ) (a : ℕ) : (cfg_C (a :: L) R) [target_tm]⊢⁺ ((((encLeft1 L).cons 0) <+ ([1] ^ (a + 1))) <{{D}} (encRight1 (bumpHead R)))
rule_D_nil_cons
    (R : List ℕ) (d : ℕ) : (cfg_D [] (d :: R)) [target_tm]⊢⁺ (cfg_A [0] (d :: R))
d_cons_cons_pre
    (L R : List ℕ) (a d : ℕ) : (cfg_D (a :: L) (d :: R)) [target_tm]⊢⁺ ((((encLeft1 L).cons 0) <+ ([1] ^ a)) <{{D}} (encRight1 (0 :: d :: R)))
rule_E_nil_cons
    (R : List ℕ) (d : ℕ) : (cfg_E [] (d :: R)) [target_tm]⊢⁺ (cfg_D [] ((d + 1) :: R))
e_cons_cons_pre
    (L R : List ℕ) (a d : ℕ) : (cfg_E (a :: L) (d :: R)) [target_tm]⊢⁺ ((((encLeft1 L).cons 0) <+ ([1] ^ (a + 1))) <{{D}} (encRight1 ((d + 1) :: R)))
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone)
absorb_zero_A_one_cons
    (L' R' : List ℕ) (d₂ : ℕ) : (cfg_A (0 :: 0 :: L') (1 :: d₂ :: R')) [target_tm]⊢⁺ (cfg_A (3 :: 0 :: L') (d₂ :: R'))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 1 D> 1` | 2 | 1 of 2 cells wrong, 37,489,152 times | `d_block_mod2` |
| `0 1 1 C> 0` | 3 | 1 of 3 cells wrong, 19,006 times | `rule_C_mod1` |
| `0 1 1 1 D> 0` | 6 | 1 of 4 cells wrong, 9,463 times | `rule_D_mod2` |
| `0 1 1 E> 0 1` | 5 | 2 of 4 cells wrong, 37,472,372 times | `rule_E_mod1` |
| `0 1 1 1 1 D> 1` | 5 | 1 of 5 cells wrong, 37,470,173 times | `d_block_mod2` |
| `0 1 1 1 1 1 C> 0` | 6 | 1 of 6 cells wrong, 18,899 times; always the cell 6 to the left | `rule_C_mod1` |
| `0 1 1 1 1 1 1 D> 0` | 9 | 1 of 7 cells wrong, 9,437 times; always the cell 7 to the left | `rule_D_mod2` |
| `0 1 1 1 1 1 E> 0 1` | 8 | 2 of 7 cells wrong, 37,453,479 times | `rule_E_mod1` |

16 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "Every overflow cycle lands on another block list": already in our reduction. Their families are the last sweeps before the halt, with odd runs at the head. Our Lean overflow laws already cover every run up to 14, which is more.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv.v, line 1432](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv.v#L1432): proved to halt together with `1LB1RF_0LC1LC_1RD0LD_0RE0RA_1LA0RB_---0RB`
- [verify/Eqv_v3.v, line 3591](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L3591): proved to halt together with `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA1LD_---0LB`

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 536,870,911 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^246.1 steps (trusted).
