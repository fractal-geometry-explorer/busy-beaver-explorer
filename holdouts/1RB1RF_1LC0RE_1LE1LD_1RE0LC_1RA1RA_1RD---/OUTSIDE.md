# What others know about 1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RDHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RDHHH.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^29.8 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for `1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---`,
> a compact 2-mode asymmetric `(1, 2)`-separator pair-stack (`dSym = 1, sSym = 0`).
> Paired with `1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 5 longer or further statements are only in the file.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack148
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack148 cfg₀
rule_C0_zero
    (b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_C0 ((0, b) :: L) R) [target_tm]⊢⁺ cfg_A (bumpHead (bumpHead L)) R
rule_C0_one_nil
    (b : ℕ) (R : List (ℕ × ℕ)) : (cfg_C0 ((1, b) :: []) R) [target_tm]⊢⁺ cfg_A [(1, 0)] ((0, 1) :: R)
rule_C0_add_two
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_C0 ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_C0 ((a, b) :: L) ((0, 0) :: R)
c0_block
    (b : ℕ) (L : List (ℕ × ℕ)) (ihL : ∀ R, L = [] ∨ ∃ cfg', ((cfg_C0 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg') : ∀ (a : ℕ) (R : List (ℕ × ℕ)), ∃ cfg', ((cfg_C0 ((a, b) :: L) R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
rule_C_000_zero
    (m : ℕ) (L R : List (ℕ × ℕ)) : (cfg_C_000 0 m L R) [target_tm]⊢⁺ cfg_A_000 m (bumpHead (bumpHead L)) R
rule_C_000_succ
    (j m : ℕ) (L R : List (ℕ × ℕ)) : (cfg_C_000 (j + 1) m L R) [target_tm]⊢⁺ cfg_C_000 j (m + 1) L R
walk_C_000
    ∀ (j m : ℕ) (L R : List (ℕ × ℕ)), (cfg_C_000 j m L R) [target_tm]⊢⁺ cfg_A_000 (m + j) (bumpHead (bumpHead L)) R
rule_A_000_one
    (L R : List (ℕ × ℕ)) : (cfg_A_000 1 L R) [target_tm]⊢⁺ cfg_B ((1, 0) :: bumpHead L) R
rule_A_000_two_nil
    (L : List (ℕ × ℕ)) : (cfg_A_000 2 L []) [target_tm]⊢⁺ cfg_A ((4, 0) :: bumpHead L) []
rule_A_000_two_zero_sep0
    (L R : List (ℕ × ℕ)) : (cfg_A_000 2 L ((0, 0) :: R)) [target_tm]⊢⁺ cfg_F_one 1 (bumpHead L) R
rule_A_000_two_zero_sep1
    (L R : List (ℕ × ℕ)) : (cfg_A_000 2 L ((0, 1) :: R)) [target_tm]⊢⁺ cfg_F_two 1 (bumpHead L) R
rule_A_000_two_succ_halt
    (d b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_A_000 2 L ((d + 1, b) :: R)) [target_tm]⊢⁺ ⟨some F, ⟨1, encLeft ((5, 0) :: bumpHead L), ([1] ^ d) +> (([0] ^ (1 + b % 2)) +> encRight R)⟩⟩
rule_A_000_three
    (L R : List (ℕ × ℕ)) : (cfg_A_000 3 L R) [target_tm]⊢⁺ cfg_C0 (bumpHead (bumpHead (bumpHead (bumpHead L)))) ((0, 0) :: (0, 0) :: R)
rule_A_000_add_three
    (n : ℕ) (L R : List (ℕ × ℕ)) : (cfg_A_000 (n + 3) L R) [target_tm]⊢⁺ cfg_A_000 n ((0, 0) :: bumpHead (bumpHead (bumpHead (bumpHead L)))) R
a_000_from_two
    (R' : List (ℕ × ℕ)) (h_two : ∀ L_2, ∃ cfg', ((cfg_A_000 2 L_2 R') [target_tm]⊢⁺ cfg') ∧ ValidOrHalt cfg') : ∀ (m : ℕ) (L_2 : List (ℕ × ℕ)), ∃ cfg', ((cfg_A_000 (m + 1) L_2 R') [target_tm]⊢⁺ cfg') ∧ ValidOrHalt cfg'
rule_F_one_nil
    (k : ℕ) (L : List (ℕ × ℕ)) : (cfg_F_one k L []) [target_tm]⊢⁺ cfg_A ((4 * k + 4, 0) :: L) []
rule_F_one_zero_sep0
    (k : ℕ) (L R : List (ℕ × ℕ)) : (cfg_F_one k L ((0, 0) :: R)) [target_tm]⊢⁺ cfg_C0 ((4 * k, 0) :: L) ((0, 1) :: R)
rule_F_one_zero_sep1
    (k : ℕ) (L R : List (ℕ × ℕ)) : (cfg_F_one k L ((0, 1) :: R)) [target_tm]⊢⁺ cfg_C_000 (2 * k + 1) 0 L R
rule_F_one_succ
    (k d b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_F_one k L ((d + 1, b) :: R)) [target_tm]⊢⁺ cfg_C0 ((4 * k + 2, 0) :: L) ((d, b) :: R)
rule_F_two_nil
    (k : ℕ) (L : List (ℕ × ℕ)) : (cfg_F_two k L []) [target_tm]⊢⁺ cfg_A ((4 * k + 4, 0) :: L) []
rule_F_two_zero_sep0
    (k : ℕ) (L R : List (ℕ × ℕ)) : (cfg_F_two k L ((0, 0) :: R)) [target_tm]⊢⁺ cfg_A ((4 * k + 4, 0) :: L) R
rule_F_two_zero_sep1
    (k : ℕ) (L R : List (ℕ × ℕ)) : (cfg_F_two k L ((0, 1) :: R)) [target_tm]⊢⁺ cfg_B ((4 * k + 5, 0) :: L) R
rule_F_two_one_sep0
    (k : ℕ) (L R : List (ℕ × ℕ)) : (cfg_F_two k L ((1, 0) :: R)) [target_tm]⊢⁺ cfg_F_one (k + 1) L R
rule_F_two_one_sep1
    (k : ℕ) (L R : List (ℕ × ℕ)) : (cfg_F_two k L ((1, 1) :: R)) [target_tm]⊢⁺ cfg_F_two (k + 1) L R
rule_F_two_add_two_halt
    (k d b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_F_two k L ((d + 2, b) :: R)) [target_tm]⊢⁺ ⟨some F, ⟨1, encLeft ((4 * k + 5, 0) :: L), ([1] ^ d) +> (([0] ^ (1 + b % 2)) +> encRight R)⟩⟩
rule_A_nil
    (L : List (ℕ × ℕ)) : (cfg_A L []) [target_tm]⊢⁺ cfg_B (bumpHead L) []
rule_A_zero_sep0_nil
    (L : List (ℕ × ℕ)) : (cfg_A L [(0, 0)]) [target_tm]⊢⁺ cfg_A ((0, 0) :: bumpHead L) []
rule_A_zero_sep0_zero_sep0
    (L R : List (ℕ × ℕ)) : (cfg_A L ((0, 0) :: (0, 0) :: R)) [target_tm]⊢⁺ cfg_F_one 0 (bumpHead L) R
rule_A_zero_sep0_zero_sep1
    (L R : List (ℕ × ℕ)) : (cfg_A L ((0, 0) :: (0, 1) :: R)) [target_tm]⊢⁺ cfg_F_two 0 (bumpHead L) R
rule_A_zero_sep0_succ_halt
    (d₂ b₂ : ℕ) (L R : List (ℕ × ℕ)) : (cfg_A L ((0, 0) :: (d₂ + 1, b₂) :: R)) [target_tm]⊢⁺ ⟨some F, ⟨1, encLeft ((1, 0) :: bumpHead L), ([1] ^ d₂) +> (([0] ^ (1 + b₂ % 2)) +> encRight R)⟩⟩
rule_A_zero_sep1
    (L R : List (ℕ × ℕ)) : (cfg_A L ((0, 1) :: R)) [target_tm]⊢⁺ cfg_A ((0, 0) :: bumpHead L) R
rule_A_one_sep0
    (L R : List (ℕ × ℕ)) : (cfg_A L ((1, 0) :: R)) [target_tm]⊢⁺ cfg_A ((0, 0) :: bumpHead L) R
rule_A_one_sep1
    (L R : List (ℕ × ℕ)) : (cfg_A L ((1, 1) :: R)) [target_tm]⊢⁺ cfg_B ((1, 0) :: bumpHead L) R
rule_A_two_sep0
    (L R : List (ℕ × ℕ)) : (cfg_A L ((2, 0) :: R)) [target_tm]⊢⁺ cfg_F_one 0 (bumpHead L) R
rule_A_two_sep1
    (L R : List (ℕ × ℕ)) : (cfg_A L ((2, 1) :: R)) [target_tm]⊢⁺ cfg_F_two 0 (bumpHead L) R
rule_A_add_three_halt
    (d b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_A L ((d + 3, b) :: R)) [target_tm]⊢⁺ ⟨some F, ⟨1, encLeft ((1, 0) :: bumpHead L), ([1] ^ d) +> (([0] ^ (1 + b % 2)) +> encRight R)⟩⟩
rule_B_nil_halt
    (R : List (ℕ × ℕ)) : (cfg_B [] R) [target_tm]⊢⁺ ⟨some F, ⟨1, encLeft [(1, 0)], encRight R⟩⟩
rule_B_zero_nil
    (b : ℕ) (L : List (ℕ × ℕ)) : (cfg_B ((0, b) :: L) []) [target_tm]⊢⁺ cfg_A (bumpHead (bumpHead (bumpHead (bumpHead (bumpHead (bumpHead L)))))) []
rule_B_one_nil
    (b : ℕ) (R : List (ℕ × ℕ)) : (cfg_B [(1, b)] R) [target_tm]⊢⁺ cfg_A [(1, 0)] ((0, 0) :: bumpHead R)
rule_B_add_two
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_B ((a + 2, b) :: L) R) [target_tm]⊢⁺ cfg_C0 ((a, b) :: L) (bumpHead (bumpHead R))
rule_C0_add_two_loop
    (m : ℕ) : ∀ (a b : ℕ) (L R : List (ℕ × ℕ)), (cfg_C0 ((a + 2 * m, b) :: L) R) [target_tm]⊢* cfg_C0 ((a, b) :: L) (List.replicate m (0, 0) ++ R)
rule_C0_one_sweep
    (m : ℕ) : ∀ (a' b' : ℕ) (L' R : List (ℕ × ℕ)), (cfg_C0 (List.replicate m (1, 0) ++ ((a', b') :: L')) R) [target_tm]⊢* cfg_C0 ((a', b') :: L') (List.replicate m (0, 1) ++ R)
rule_F_two_one_sep1_sweep
    (m : ℕ) : ∀ (k : ℕ) (L R : List (ℕ × ℕ)), (cfg_F_two k L (List.replicate m (1, 1) ++ R)) [target_tm]⊢* cfg_F_two (k + m) L R
mode_B_ge1_nonhalting
    (a b : ℕ) (L' R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_B ((a + 1, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_B_zero_nil_nonhalting
    (b : ℕ) (L' : List (ℕ × ℕ)) : ∃ cfg', ((cfg_B ((0, b) :: L') []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_A_nil_nonhalting
    (L : List (ℕ × ℕ)) : ∃ cfg', ((cfg_A L []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_A_one_nonhalting
    (L R' : List (ℕ × ℕ)) (b : ℕ) : ∃ cfg', ((cfg_A L ((1, b) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_A_zero_sep1_nonhalting
    (L R' : List (ℕ × ℕ)) : ∃ cfg', ((cfg_A L ((0, 1) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
safeModeB148_nonhalting
    (L R : List (ℕ × ℕ)) (h : SafeModeB148 L R) : ∃ cfg', ((cfg_B L R) [target_tm]⊢⁺ cfg') ∧ ValidStack148 cfg'
turnaround_A_nil_enters_safeModeB
    (L : List (ℕ × ℕ)) : ((cfg_A L []) [target_tm]⊢⁺ cfg_B (bumpHead L) []) ∧ SafeModeB148 (bumpHead L) []
turnaround_A_one_sep1_enters_safeModeB
    (L R : List (ℕ × ℕ)) : ((cfg_A L ((1, 1) :: R)) [target_tm]⊢⁺ cfg_B ((1, 0) :: bumpHead L) R) ∧ SafeModeB148 ((1, 0) :: bumpHead L) R
counterexample_validStack148_A_00_10_halts
    ValidStack148 (cfg_A [(1, 0)] [(0, 0), (1, 0)]) ∧ ∃ c, ((cfg_A [(1, 0)] [(0, 0), (1, 0)]) [target_tm]⊢⁺ c) ∧ (step target_tm c).isNone
counterexample_safeModeB148_B_10_00_00_halts
    ValidStack148 (cfg_B [(1, 0), (0, 0)] [(0, 0)]) ∧ SafeModeB148 [(1, 0), (0, 0)] [(0, 0)] ∧ ∃ c, ((cfg_B [(1, 0), (0, 0)] [(0, 0)]) [target_tm]⊢⁺ c) ∧ (step target_tm c).isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
rule_C0_one_cons
    (b a' b' : ℕ) (L' R : List (ℕ × ℕ)) : (cfg_C0 ((1, b) :: (a', b') :: L') R) [target_tm]⊢⁺ cfg_C0 ((a', b') :: L') ((0, 1) :: R)
c0_closed_cons
    ∀ (L : List (ℕ × ℕ)) (a b : ℕ) (R : List (ℕ × ℕ)), ∃ cfg', ((cfg_C0 ((a, b) :: L) R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
f_one_two_closed
    ∀ (R : List (ℕ × ℕ)), (∀ k L, ∃ cfg', ((cfg_F_one k L R) [target_tm]⊢⁺ cfg') ∧ ValidOrHalt cfg') ∧ (∀ k L, ∃ cfg', ((cfg_F_two k L R) [target_tm]⊢⁺ cfg') ∧ ValidOrHalt cfg') | [] => ⟨fun k L => ⟨cfg_A ((4 * k + 4, 0) :: L) [], rule_F_one_nil k L, Or.inl ⟨.A, (4 * k + 4, 0) :: L, [], rfl⟩⟩, fun k L => ⟨cfg_A ((4 * k + 4, 0) :: L) [], rule_F_two_nil k L, Or.inl ⟨.A, (4 * k + 4, 0) :: L, [], rfl⟩⟩⟩ | (d, b) :: R' => by have ihR'
mode_A_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_A L R) [target_tm]⊢⁺ cfg') ∧ ValidOrHalt cfg'
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 0 1 0 1 1` | 4 | 1 of 4 cells wrong, 16,044,085 times | `counterexample_validStack148_A_00_10_halts` |
| `0 1 0 1 1 B> 0 1` | 17 | 1 of 6 cells wrong, 4,687,406 times; always the cell 5 to the left | `counterexample_safeModeB148_B_10_00_00_halts` |

- Not shown to be complete: there may be other ways to halt.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Same design as a family proved to halt, with multiplier 2.
- Tracker: simulated to: 1e187 steps

## Used here

- DeepMind's map ran here for 620,756,991 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^11.2 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^521 steps without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
