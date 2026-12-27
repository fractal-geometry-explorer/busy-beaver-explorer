# What others know about 1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LA_1LC0RE_HHH0LD_1LA0LF_1RA1RE_1LA0LB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LA_1LC0RE_HHH0LD_1LA0LF_1RA1RE_1LA0LB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^9.7 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB`.
>
> A fixed `000`-separator (`sepR = 3`) bounded stack counter admitting a two-phase
> block/return decomposition: stride-2 countdown (`countdown_C_zero_loop`), even/odd block
> drains (`c_even_cons_drain`, `c_odd_cons_drain`), 1-pass affine list reversal
> (`b0_ge3_drain_right_loop`), and a singleton halving cascade (`[2k + 4] |-> [k]`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 2 longer or further statements are only in the file.

```text
init_to_cfg_B0
    (init []) [target_tm]⊢⁺ (cfg_B0 [0] [])
init_reaches_valid_stack
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ IsInValidStackSystem262 cfg₀
init_reaches_active_b0
    ((init []) [target_tm]⊢⁺ (cfg_B0 [0] [])) ∧ ActiveStack262 [0]
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List ℕ), ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a)
e_walk_right
    (k : ℕ) (l r : tape) : (l {{E}}> (([1] ^ k) +> r)) [target_tm]⊢* ((l <+ ([1] ^ k)) {{E}}> r)
a_walk_left
    (k : ℕ) (l r : tape) : ((l <+ ([1] ^ k)) <{{A}} r) [target_tm]⊢* (l <{{A}} (([1] ^ k) +> r))
rule_A_nil
    (L : List ℕ) : (cfg_A L []) [target_tm]⊢⁺ (cfg_B0 (bumpHead L) [])
step_B0_to_C
    (L R : List ℕ) : (cfg_B0 L R) [target_tm]⊢⁺ (cfg_C_step L (headWeight R) R.tail)
step_B3_to_C
    (L R : List ℕ) : (cfg_B3 L R) [target_tm]⊢⁺ (cfg_C_step L 0 R)
rule_C_zero_nil
    (r : ℕ) (R : List ℕ) : (cfg_C_step [0] r R) [target_tm]⊢⁺ (cfg_A [0] ((r + 1) :: R))
rule_C_one_nil
    (r : ℕ) (R : List ℕ) : (cfg_C_step [1] r R) [target_tm]⊢⁺ (cfg_A [00] (r :: R))
rule_C_two
    (L : List ℕ) (r : ℕ) (R : List ℕ) : (cfg_C_step (2 :: L) r R) [target_tm]⊢⁺ (cfg_B3 L (r :: R))
rule_C_three
    (L : List ℕ) (r : ℕ) (R : List ℕ) : (cfg_C_step (3 :: L) r R) [target_tm]⊢⁺ (cfg_A (0 :: bumpHead L) ((r + 1) :: R))
rule_C_ge4
    (a : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) : (cfg_C_step ((a + 4) :: L) r R) [target_tm]⊢⁺ (cfg_B0 (1 :: a :: L) (r :: R))
rule_C_three_contract
    (L : List ℕ) (r : ℕ) (R : List ℕ) : (cfg_C_step (3 :: L) r R) [target_tm]⊢⁺ (cfg_B0 ((r + 2) :: 1 :: bumpHead L) R)
rule_C_ge4_contract
    (a : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) : (cfg_C_step ((a + 4) :: L) r R) [target_tm]⊢⁺ (cfg_B0 ((r + 2) :: (a + 2) :: bumpHead L) R)
countdown_C_zero_step
    (a : ℕ) (L R : List ℕ) : (cfg_C_step ((a + 4) :: L) 0 R) [target_tm]⊢⁺ (cfg_C_step ((a + 2) :: bumpHead L) 0 (bumpHead R))
countdown_C_zero_loop
    (k a : ℕ) (L R : List ℕ) : (cfg_C_step ((a + 2 * k + 2) :: L) 0 R) [target_tm]⊢* (cfg_C_step ((a + 2) :: bumpHeadBy k L) 0 (bumpHeadBy k R))
rule_C_three_zero_contract
    (L R : List ℕ) : (cfg_C_step (3 :: L) 0 R) [target_tm]⊢⁺ (cfg_C_step (1 :: bumpHead L) 0 (bumpHead R))
rule_C_two_contract
    (L : List ℕ) (r : ℕ) (R : List ℕ) : (cfg_C_step (2 :: L) r R) [target_tm]⊢⁺ (cfg_C_step L 0 (r :: R))
rule_C_zero_nil_contract
    (r : ℕ) (R : List ℕ) : (cfg_C_step [0] r R) [target_tm]⊢⁺ (cfg_B0 [r + 2, 1] R)
rule_C_one_nil_contract
    (r : ℕ) (R : List ℕ) : (cfg_C_step [1] r R) [target_tm]⊢⁺ (cfg_B0 [r + 1, 1, 0] R)
rule_C_twos_zero_loop
    (k : ℕ) (L R : List ℕ) : (cfg_C_step (List.replicate k 2 ++ L) 0 R) [target_tm]⊢* (cfg_C_step L 0 (List.replicate k 0 ++ R))
rule_C_twos_all
    (k : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) : (cfg_C_step (List.replicate (k + 1) 2 ++ L) r R) [target_tm]⊢⁺ (cfg_C_step L 0 (List.replicate k 0 ++ (r :: R)))
c_halving_cascade_step
    (k r : ℕ) (R : List ℕ) : (cfg_C_step [2 * k + 8, 1] 0 (r :: R)) [target_tm]⊢⁺ (cfg_C_step [k + 4] 0 (0 :: (r + k + 3) :: R))
c_four_one_halts
    (R : List ℕ) : ∃ r' R', ((cfg_C_step [4, 1] 0 R) [target_tm]⊢⁺ (cfg_C_step [] r' R')) ∧ (step target_tm (cfg_C_step [] r' R')).isNone
c_zero_preserves_hasNonTwo
    (L : List ℕ) (r : ℕ) (R : List ℕ) : ∃ L', ((cfg_C_step (0 :: L) r R) [target_tm]⊢⁺ (cfg_B0 L' R)) ∧ ∃ x ∈ L', x ≠ 2
c_one_onlyBottomZero_preserves_hasNonTwo
    (L : List ℕ) (h : OnlyBottomZero (1 :: L)) (r : ℕ) (R : List ℕ) : ∃ L', ((cfg_C_step (1 :: L) r R) [target_tm]⊢⁺ (cfg_B0 L' R)) ∧ ∃ x ∈ L', x ≠ 2
c_three_preserves_hasNonTwo
    (L : List ℕ) (r : ℕ) (R : List ℕ) : ∃ L', ((cfg_C_step (3 :: L) r R) [target_tm]⊢⁺ (cfg_B0 L' R)) ∧ ∃ x ∈ L', x ≠ 2
c_ge5_preserves_hasNonTwo
    (a : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) : ∃ L', ((cfg_C_step ((a + 5) :: L) r R) [target_tm]⊢⁺ (cfg_B0 L' R)) ∧ ∃ x ∈ L', x ≠ 2
c_four_r_pos_preserves_hasNonTwo
    (L : List ℕ) (r : ℕ) (R : List ℕ) : ∃ L', ((cfg_C_step (4 :: L) (r + 1) R) [target_tm]⊢⁺ (cfg_B0 L' R)) ∧ ∃ x ∈ L', x ≠ 2
c_four_nil_preserves_hasNonTwo
    (r : ℕ) (R : List ℕ) : ∃ L', ((cfg_C_step [4] r R) [target_tm]⊢⁺ (cfg_B0 L' R)) ∧ ∃ x ∈ L', x ≠ 2
c_sweep_reaches_B0_of_hasNonTwo
    (L : List ℕ) (h : ∃ a ∈ L, a ≠ 2) : ∀ (r : ℕ) (R : List ℕ), ∃ a' L' R', (cfg_C_step L r R) [target_tm]⊢⁺ (cfg_B0 (a' :: L') R')
c_step_preserves_valid
    (L : List ℕ) (hL : ShieldedZeroL L) (r : ℕ) (R : List ℕ) : (step target_tm (cfg_C_step L r R)).isNone ∨ ∃ cfg', ((cfg_C_step L r R) [target_tm]⊢⁺ cfg') ∧ IsInValidStackSystem262 cfg'
b0_ge3_step
    (a r : ℕ) (L R : List ℕ) : (cfg_B0 ((a + 3) :: L) (r :: R)) [target_tm]⊢⁺ (cfg_B0 ((r + 3) :: (a + 1) :: bumpHead L) R)
b0_ge3_drain_right_loop
    (a : ℕ) (L R : List ℕ) : (cfg_B0 ((a + 3) :: L) R) [target_tm]⊢* (cfg_B0 (((drainRight a L R).1 + 3) :: (drainRight a L R).2) [])
b0_ge3_drain_right_plus
    (a r : ℕ) (L R : List ℕ) : (cfg_B0 ((a + 3) :: L) (r :: R)) [target_tm]⊢⁺ (cfg_B0 (((drainRight a L (r :: R)).1 + 3) :: (drainRight a L (r :: R)).2) [])
c_four_one_twos_halts
    (k : ℕ) (R : List ℕ) : ∃ r' R', ((cfg_C_step (4 :: 1 :: List.replicate k 2) 0 R) [target_tm]⊢⁺ (cfg_C_step [] r' R')) ∧ (step target_tm (cfg_C_step [] r' R')).isNone
c_singleton_even_drain
    (k r : ℕ) (R : List ℕ) : (cfg_C_step [2 * k + 4] 0 (r :: R)) [target_tm]⊢⁺ (cfg_C_step [k] 0 (0 :: (r + k + 1) :: R))
c_singleton_odd_drain
    (k r : ℕ) (R : List ℕ) : (cfg_C_step [2 * k + 3] 0 (r :: R)) [target_tm]⊢⁺ (cfg_B0 [r + k + 3, k + 4, 1] R)
c_singleton_odd_full_return
    (k r : ℕ) (R : List ℕ) : (cfg_C_step [2 * k + 3] 0 (r :: R)) [target_tm]⊢⁺ (cfg_B0 (((drainRight (r + k) [k + 4, 1] R).1 + 3) :: (drainRight (r + k) [k + 4, 1] R).2) [])
c_four_one_hasNonTwo_preserves
    (L R : List ℕ) (hL : ∃ x ∈ L, x ≠ 2) : ∃ L', ((cfg_C_step (4 :: 1 :: L) 0 R) [target_tm]⊢⁺ (cfg_B0 L' R)) ∧ ∃ x ∈ L', x ≠ 2
c_exit_dichotomy
    (a : ℕ) (ha : a ≠ 2) (L : List ℕ) (hbot : OnlyBottomZero (a :: L)) (r : ℕ) (R : List ℕ) : (∃ L', ((cfg_C_step (a :: L) r R) [target_tm]⊢⁺ (cfg_B0 L' R)) ∧ ActiveStack262 L') ∨ (∃ r' R', ((cfg_C_step (a :: L) r R) [target_tm]⊢⁺ (cfg_C_step [] r' R')) ∧ (step target_tm (cfg_C_step [] r' R')).isNone)
b0_step_dichotomy
    (L R : List ℕ) (hL : ActiveStack262 L) : (∃ L' R', ((cfg_B0 L R) [target_tm]⊢⁺ (cfg_B0 L' R')) ∧ ActiveStack262 L') ∨ (∃ r' R', ((cfg_B0 L R) [target_tm]⊢⁺ (cfg_C_step [] r' R')) ∧ (step target_tm (cfg_C_step [] r' R')).isNone)
c_eight_to_four_one
    (r : ℕ) (R : List ℕ) : (cfg_C_step [8] 0 (r :: R)) [target_tm]⊢⁺ (cfg_C_step [4, 1] 0 ((r + 2) :: R))
c_eight_halts
    (r : ℕ) (R : List ℕ) : ∃ r' R', ((cfg_C_step [8] 0 (r :: R)) [target_tm]⊢⁺ (cfg_C_step [] r' R')) ∧ (step target_tm (cfg_C_step [] r' R')).isNone
c_halvingSingleton_halts
    (m : ℕ) : ∀ (r : ℕ) (R : List ℕ), ∃ r' R', ((cfg_C_step [halvingSingleton m] 0 (r :: R)) [target_tm]⊢⁺ (cfg_C_step [] r' R')) ∧ (step target_tm (cfg_C_step [] r' R')).isNone
c_halvingPair_halts
    (m r : ℕ) (R : List ℕ) : ValidBlockL [halvingPairHead m, 1] ∧ ActiveStack262 [halvingPairHead m, 1] ∧ ∃ r' R', ((cfg_C_step [halvingPairHead m, 1] 0 (r :: R)) [target_tm]⊢⁺ (cfg_C_step [] r' R')) ∧ (step target_tm (cfg_C_step [] r' R')).isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z :: R)))
rule_A_cons
    (L R : List ℕ) (d : ℕ) : (cfg_A L (d :: R)) [target_tm]⊢⁺ (cfg_B0 ((d + 1) :: bumpHead L) R)
rule_C_zero_cons
    (b r : ℕ) (L R : List ℕ) : (cfg_C_step (0 :: b :: L) r R) [target_tm]⊢⁺ (cfg_A (bumpHead L) ((r + b + 2) :: R))
rule_C_one_cons
    (b r : ℕ) (L R : List ℕ) : (cfg_C_step (1 :: b :: L) r R) [target_tm]⊢⁺ (cfg_A ((b + 1) :: bumpHead L) (r :: R))
c_step_closed
    (L : List ℕ) (r : ℕ) (R : List ℕ) : (step target_tm (cfg_C_step L r R)).isNone ∨ ∃ cfg', ((cfg_C_step L r R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem1 cfg'
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone)
rule_C_one_cons_contract
    (b r : ℕ) (L R : List ℕ) : (cfg_C_step (1 :: b :: L) r R) [target_tm]⊢⁺ (cfg_B0 ((r + 1) :: (b + 2) :: bumpHead L) R)
rule_C_zero_cons_contract
    (b r : ℕ) (L R : List ℕ) : (cfg_C_step (0 :: b :: L) r R) [target_tm]⊢⁺ (cfg_B0 ((r + b + 3) :: bumpHead (bumpHead L)) R)
c_even_cons_drain
    (k b r : ℕ) (L R : List ℕ) : (cfg_C_step ((2 * k + 6) :: b :: L) 0 (r :: R)) [target_tm]⊢⁺ (cfg_C_step ((b + k + 2) :: L) 0 (0 :: (r + k + 2) :: R))
c_odd_cons_drain
    (k b r : ℕ) (L R : List ℕ) : (cfg_C_step ((2 * k + 3) :: b :: L) 0 (r :: R)) [target_tm]⊢⁺ (cfg_B0 ((r + k + 3) :: (b + k + 5) :: bumpHead (bumpHead L)) R)
valid_stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInValidStackSystem262 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInValidStackSystem262 cfg' ∨ (step target_tm cfg').isNone)
b0_ge3_step_cons
    (a r : ℕ) (L R : List ℕ) : (cfg_B0 ((a + 3) :: L) (r :: R)) [target_tm]⊢⁺ (cfg_B0 ((r + 3) :: (a + 1) :: bumpHead L) R)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 1 1 0 1 1 1 1 C> 1 1 0 0 0` | 33 | 1 of 13 cells wrong, once; always the cell 8 to the left | `c_four_one_halts`, `c_four_one_twos_halts` |
| `0 0 0 1 1 1 1 1 1 1 1 C> 1 1 0 0 0` | 95 | 1 of 15 cells wrong, 3 times | `c_eight_halts`, `c_halvingSingleton_halts` |
| `0 0 1 1 1 0 1 1 0 1 1 1 1 C> 1 1 0 0 0` | 37 | 3 of 17 cells wrong, 2,412 times | `c_four_one_twos_halts` |
| `0 0 1 1 1 0 1 1 1 0 1 1 0 1 1 1 1 C> 1 1 0 0 0` | 41 | 2 of 21 cells wrong, 3 times | `c_four_one_twos_halts` |
| `001110111011101101111 C> 11000` | 45 | 3 of 25 cells wrong, once | `c_four_one_twos_halts` |
| `0001101111111111111111 C> 11000` | 358 | 2 of 26 cells wrong, 4 times | `c_halvingPair_halts` |
| `000011111111111111111111 C> 11000` | 468 | 1 of 28 cells wrong, 4 times | `c_halvingSingleton_halts` |
| `0011101110111011101101111 C> 11000` | 49 | 4 of 29 cells wrong, 2 times | `c_four_one_twos_halts` |

2 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "Unary blocks used up together": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 4.7e18 steps

## Used here

- DeepMind's map ran here for 52,428,799 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^39.0 steps (trusted).
