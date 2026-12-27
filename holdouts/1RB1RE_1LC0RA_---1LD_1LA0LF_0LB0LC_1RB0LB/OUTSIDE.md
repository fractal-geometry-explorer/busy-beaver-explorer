# What others know about 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RE_1LC0RA_HHH1LD_1LA0LF_0LB0LC_1RB0LB.lean](https://github.com/google-deepmind/cryptids/blob/5eb4b21/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RE_1LC0RA_HHH1LD_1LA0LF_0LB0LC_1RB0LB.lean) (pull request 108, open at `5eb4b21`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack.
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack346
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack346 cfg₀
d_shift_00
    (k : ℕ) (L : List (ℕ × ℕ)) (r : tape) : (⟨some D, ⟨0, encLeft (prepend00 k L), r⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢* (⟨some D, ⟨0, encLeft L, ([10] ^ k) +> r⟩⟩ : Cfg (Fin 2) (Fin 6))
d_bounce_push01
    (L_rest : List (ℕ × ℕ)) (r : tape) : (⟨some D, ⟨0, encLeft (push01 L_rest), r⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ((encLeft (push01 (bumpHeadL L_rest))) {{B}}> r)
b_shift_10
    (k : ℕ) (L : List (ℕ × ℕ)) (r : tape) : ((encLeft L) {{B}}> (([10] ^ k) +> r)) [target_tm]⊢* ((encLeft (prepend00 k L)) {{B}}> r)
b0_and_b00_reaches_d0_len
    (n : ℕ) : (∀ (L R : List (ℕ × ℕ)), L.length ≤ n → ∃ cfg', ((cfgB0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)) ∧ (∀ (L R : List (ℕ × ℕ)), L.length ≤ n → ∃ cfg', ((cfgB00 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone))
b0_reaches_d0
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfgB0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
b00_reaches_d0
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfgB00 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
br_reaches_d0_len
    (n : ℕ) : ∀ (R : List (ℕ × ℕ)), R.length ≤ n → ∀ (k : ℕ) (L_rest : List (ℕ × ℕ)) (d1 c1 : ℕ), R ≠ [] → R = (d1, c1) :: R.tail → ∃ cfg', ((cfgBR (prepend00 k (push01 L_rest)) R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
br_reaches_d0
    (L_rest : List (ℕ × ℕ)) (d1 c1 : ℕ) (R' : List (ℕ × ℕ)) : ∃ cfg', ((cfgBR (push01 L_rest) ((d1, c1) :: R')) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
rule_d0
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .D0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
d0_zero_sep0_step
    (a2 b2 : ℕ) (L R : List (ℕ × ℕ)) : (evalStackCfg .D0 ((0, 0) :: (a2, b2) :: L) R) [target_tm]⊢⁺ evalStackCfg .D0 ((a2, b2) :: L) ((0, 0) :: R)
d0_zero_sep0_sweep
    (k : ℕ) (a2 b2 : ℕ) (L R : List (ℕ × ℕ)) : (evalStackCfg .D0 (List.replicate k (0, 0) ++ (a2, b2) :: L) R) [target_tm]⊢* evalStackCfg .D0 ((a2, b2) :: L) (List.replicate k (0, 0) ++ R)
d0_one_sep1_step
    (a2 b2 : ℕ) (L R : List (ℕ × ℕ)) : (evalStackCfg .D0 ((1, 1) :: (a2, b2) :: L) R) [target_tm]⊢⁺ evalStackCfg .D0 ((a2, b2) :: L) ((2, 0) :: R)
d0_one_sep1_sweep
    (k : ℕ) (a2 b2 : ℕ) (L R : List (ℕ × ℕ)) : (evalStackCfg .D0 (List.replicate k (1, 1) ++ (a2, b2) :: L) R) [target_tm]⊢* evalStackCfg .D0 ((a2, b2) :: L) (List.replicate k (2, 0) ++ R)
d0_peel4_step
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (evalStackCfg .D0 ((a + 4, b) :: L) R) [target_tm]⊢⁺ evalStackCfg .D0 ((a, b) :: L) ((2, 0) :: R)
d0_peel4_loop
    (k a b : ℕ) (L R : List (ℕ × ℕ)) : (evalStackCfg .D0 ((a + 4 * k, b) :: L) R) [target_tm]⊢* evalStackCfg .D0 ((a, b) :: L) (List.replicate k (2, 0) ++ R)
d0_nil_nil_nonhalting
    ∃ cfg', ((evalStackCfg .D0 [] []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
d0_zero_singleton_nonhalting
    (b : ℕ) (R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .D0 [(0, b)] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
d0_zero_sep0_nonhalting
    (b a2 b2 : ℕ) (L'' R : List (ℕ × ℕ)) (hb : b % 2 = 0) : ∃ cfg', ((evalStackCfg .D0 ((0, b) :: (a2, b2) :: L'') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
d0_one_singleton_nonhalting
    (b : ℕ) (R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .D0 [(1, b)] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
d0_one_sep1_nonhalting
    (b a2 b2 : ℕ) (L'' R : List (ℕ × ℕ)) (hb : b % 2 = 1) : ∃ cfg', ((evalStackCfg .D0 ((1, b) :: (a2, b2) :: L'') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
d0_three_nonhalting
    (b : ℕ) (L' R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .D0 ((3, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
d0_ge4_nonhalting
    (a b : ℕ) (L' R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .D0 ((a + 4, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
cfgB0_zero_singleton_valid346
    (b : ℕ) (R : List (ℕ × ℕ)) : ((cfgB0 [(0, b)] R) [target_tm]⊢⁺ evalStackCfg .D0 [] (bump2 R)) ∧ ValidStack346 (evalStackCfg .D0 [] (bump2 R))
cfgB00_zero_singleton_valid346
    (b : ℕ) (R : List (ℕ × ℕ)) : ((cfgB00 [(0, b)] R) [target_tm]⊢⁺ evalStackCfg .D0 [] ((1, 1) :: R)) ∧ ValidStack346 (evalStackCfg .D0 [] ((1, 1) :: R))
counterexample_validStack346_D0_two_singleton_halts
    (b : ℕ) (R : List (ℕ × ℕ)) : ValidStack346 (evalStackCfg .D0 [(2, b)] R) ∧ ∃ cfg', ((evalStackCfg .D0 [(2, b)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack346_D0_two_even_b00_halts
    (b2 : ℕ) (R : List (ℕ × ℕ)) : ValidStack346 (evalStackCfg .D0 [(2, 0), (2, b2)] R) ∧ ∃ cfg', ((evalStackCfg .D0 [(2, 0), (2, b2)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack346_D0_six_singleton_halts
    (b : ℕ) (R : List (ℕ × ℕ)) : ValidStack346 (evalStackCfg .D0 [(6, b)] R) ∧ ∃ cfg', ((evalStackCfg .D0 [(6, b)] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
validStack346_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack346 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack346 cfg' ∨ (step target_tm cfg').isNone)
counterexample_validStack346_D0_two_odd_cons_halts
    (a2 b2 : ℕ) (L'' R : List (ℕ × ℕ)) : ValidStack346 (evalStackCfg .D0 ((2, 1) :: (a2, b2) :: L'') R) ∧ ∃ cfg', ((evalStackCfg .D0 ((2, 1) :: (a2, b2) :: L'') R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 1 1 1 D> 0` | 7 | 1 of 5 cells wrong, 4,993,044 times | `counterexample_validStack346_D0_two_singleton_halts`, `counterexample_validStack346_D0_two_odd_cons_halts` |
| `0 0 1 1 1 0 1 1 1 D> 0` | 11 | 1 of 9 cells wrong, once; always the cell 6 to the left | `counterexample_validStack346_D0_two_even_b00_halts` |
| `0 0 1 1 1 1 1 1 1 D> 0` | 17 | 1 of 9 cells wrong, 212,016 times | `counterexample_validStack346_D0_six_singleton_halts` |

- Not shown to be complete: there may be other ways to halt.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 7830](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L7830): proved to halt together with `1RB0LB_1LC0RE_---1LD_1LE0LA_1RB1RF_0LB0LC`

## Wiki and community tracker

- Tracker class: Chaotic 1dCA-like in bouncer.
- Newer tracker: Chaotic. Screened only.
- Tracker: simulated to: 1.1e13 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^13.0 steps (trusted).
