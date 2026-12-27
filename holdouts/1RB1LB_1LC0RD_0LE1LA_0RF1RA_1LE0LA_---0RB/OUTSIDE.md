# What others know about 1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_HHH0RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_HHH0RB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^1.9 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB`
> (https://wiki.bbchallenge.org/wiki/User:RobinCodes/Next_Steps).
>
> The machine reduces to an asymmetric 4-mode (`EL`, `AL0`, `AL1`, `AL2`) two-sided digit-stack
> system whose left stack encodes `1^{a+1}` blocks separated by single `0`s while the right stack
> allows both `0` and `00` separators (`1 + (b mod 2)`). From `init []`, an explicit finite trace
> enters `.AL0` with non-trivial multi-block stacks, closed under bidirectional sweeps and arbitrary
> stack transfer.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack4
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack4 cfg₀
reachesA_closes
    (L : List (ℕ × ℕ)) {cfg : Cfg (Fin 2) (Fin 6)} (h : ReachesA (encLeft L) cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
step_ABD_one
    (U Z : tape) : ((1 >> U) {{A}}> (1 >> Z)) [target_tm]⊢⁺ ((1 >> 0 >> U) {{A}}> Z)
loop_ABD
    (m : ℕ) : ∀ (U Y : tape), ((1 >> U) {{A}}> (([1] ^ m) +> (0 >> Y))) [target_tm]⊢⁺ ((1 >> 1 >> (([0] ^ m) +> U)) {{B}}> Y)
step_B_zero_turn
    (U : tape) (R' : List (ℕ × ℕ)) : ((1 >> 1 >> U) {{B}}> (([0] ^ 1) +> encRight R')) [target_tm]⊢⁺ pfxACfg (1 >> U) 0 (pushTwo 0 R')
step_E_zero
    (U Z : tape) : ((0 >> U) <{{E}} Z) [target_tm]⊢⁺ (U <{{E}} (1 >> Z))
loop_E
    (m : ℕ) : ∀ (X Z : tape), (((([0] ^ m) +> (1 >> X))) <{{E}} Z) [target_tm]⊢⁺ (X <{{A}} (0 >> (([1] ^ m) +> Z)))
b_pass_closes
    (L R : List (ℕ × ℕ)) {cfg : Cfg (Fin 2) (Fin 6)} (hstep : cfg [target_tm]⊢⁺ ((1 >> encLeft L) {{B}}> encRight R)) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
close_pfxA_zero_encLeft
    (L'' : List (ℕ × ℕ)) (p' : ℕ) (hp' : p' < 3) (R_out : List (ℕ × ℕ)) : ∃ cfg', ((pfxACfg (0 >> encLeft L'') p' R_out) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
close_one_zero_plus
    (c : ℕ) (L' : List (ℕ × ℕ)) (p : ℕ) (hp : p < 3) (R : List (ℕ × ℕ)) : ∃ cfg', ((pfxACfg (1 >> (([0] ^ (c + 1)) +> encLeft L')) p R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
step_EL_empty
    (R : List (ℕ × ℕ)) : (cfg_EL [] R) [target_tm]⊢⁺ cfg_EL [] (bumpR R)
step_EL_zero
    (b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_EL ((0, b) :: L) R) [target_tm]⊢⁺ cfg_AL0 L (pushTwo 0 R)
step_EL_succ
    (a b : ℕ) (L R : List (ℕ × ℕ)) : (cfg_EL ((a + 1, b) :: L) R) [target_tm]⊢⁺ cfg_AL1 ((a, b) :: L) R
step_AL0_zero_succ
    (b a b₂ : ℕ) (L R : List (ℕ × ℕ)) : (cfg_AL0 ((0, b) :: (a + 1, b₂) :: L) R) [target_tm]⊢⁺ cfg_AL0 ((a, b₂) :: L) (bumpR (pushTwo 0 R))
step_AL2_one_succ
    (b a b₂ : ℕ) (L R : List (ℕ × ℕ)) : (cfg_AL2 ((1, b) :: (a + 1, b₂) :: L) R) [target_tm]⊢⁺ cfg_AL2 ((a, b₂) :: L) (pushTwo 0 (pushTwo 0 R))
drain_AL2_twos
    (k : ℕ) : ∀ (L R : List (ℕ × ℕ)), (cfg_AL2 ((1, 0) :: push20_4 (k + 1) L) R) [target_tm]⊢⁺ cfg_AL2 ((1, 0) :: L) (iterPushTwo0_4 (k + 1) R)
step_D_one_s0
    (k : ℕ) (X : tape) (R' : List (ℕ × ℕ)) : (((([0] ^ (k + 1)) +> (1 >> X))) {{D}}> (0 >> encRight ((1, 0) :: R'))) [target_tm]⊢⁺ (((([0] ^ (k + 3 + 1)) +> (1 >> X))) {{D}}> (0 >> encRight R'))
drain_D_ones
    (m : ℕ) : ∀ (k : ℕ) (X : tape) (R : List (ℕ × ℕ)), (((([0] ^ (k + 1)) +> (1 >> X))) {{D}}> (0 >> encRight (push10_4 (m + 1) R))) [target_tm]⊢⁺ (((([0] ^ (k + 3 * (m + 1) + 1)) +> (1 >> X))) {{D}}> (0 >> encRight R))
mode_EL_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_EL L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AL1_nil_nonhalting
    (R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AL1 [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AL2_nil_nonhalting
    (R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AL2 [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AL_zero_nil_nonhalting
    (b : ℕ) (p : ℕ) (hp : p < 3) (R : List (ℕ × ℕ)) : ∃ cfg', ((pfxACfg (encLeft [(0, b)]) p R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
step_AL0_nil_nil
    (cfg_AL0 [] []) [target_tm]⊢⁺ cfg_AL0 [] [(1, 0)]
mode_AL0_nil_nil_nonhalting
    ∃ cfg', ((cfg_AL0 [] []) [target_tm]⊢⁺ cfg') ∧ ValidStack4 cfg'
step_AL1_zero_succ
    (b a b₂ : ℕ) (L R : List (ℕ × ℕ)) : (cfg_AL1 ((0, b) :: (a + 1, b₂) :: L) R) [target_tm]⊢⁺ cfg_AL0 ((a, b₂) :: L) (bumpR (pushTwo 1 R))
step_AL2_zero_succ
    (b a b₂ : ℕ) (L R : List (ℕ × ℕ)) : (cfg_AL2 ((0, b) :: (a + 1, b₂) :: L) R) [target_tm]⊢⁺ cfg_AL0 ((a, b₂) :: L) (bumpR (pushTwo 2 R))
step_AL0_nil_double_00
    (R : List (ℕ × ℕ)) : (cfg_AL0 [] ((0, 0) :: (0, 0) :: R)) [target_tm]⊢⁺ cfg_AL1 [] ((1, 0) :: bumpR R)
mode_AL0_nil_double_00_nonhalting
    (R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_AL0 [] ((0, 0) :: (0, 0) :: R)) [target_tm]⊢⁺ cfg') ∧ ValidStack4 cfg'
counterexample_validStack4_AL0_nil_00_halts
    ValidStack4 (cfg_AL0 [] [(0, 0)]) ∧ ∃ cfg', ((cfg_AL0 [] [(0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack4_AL0_nil_01_halts
    (R : List (ℕ × ℕ)) : ValidStack4 (cfg_AL0 [] ((0, 1) :: R)) ∧ ∃ cfg', ((cfg_AL0 [] ((0, 1) :: R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack4_AL0_nil_00_11_halts
    (R : List (ℕ × ℕ)) : ValidStack4 (cfg_AL0 [] ((0, 0) :: (1, 1) :: R)) ∧ ∃ cfg', ((cfg_AL0 [] ((0, 0) :: (1, 1) :: R)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack4_AL1_one_00_halts
    (L : List (ℕ × ℕ)) : ValidStack4 (cfg_AL1 ((1, 0) :: L) [(0, 0)]) ∧ ∃ cfg', ((cfg_AL1 ((1, 0) :: L) [(0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack4_EL_two_00_halts
    (L : List (ℕ × ℕ)) : ValidStack4 (cfg_EL ((2, 0) :: L) [(0, 0)]) ∧ ∃ cfg', ((cfg_EL ((2, 0) :: L) [(0, 0)]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_EL_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_EL L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_AL_closed
    (p : ℕ) (hp : p < 3) (L R : List (ℕ × ℕ)) : ∃ cfg', ((pfxACfg (encLeft L) p R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
validStack4_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack4 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack4 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 0 1 0 0` | 3 | 1 of 3 cells wrong, 8,314,992 times | `counterexample_validStack4_AL0_nil_00_halts`, `counterexample_validStack4_AL0_nil_01_halts` |
| `1 A> 1 0 1 0 0` | 6 | 1 of 5 cells wrong, 4,168,693 times | `counterexample_validStack4_AL1_one_00_halts` |
| `1 1 E> 1 1 0 0` | 7 | 2 of 5 cells wrong, 4,146,958 times | `counterexample_validStack4_EL_two_00_halts` |
| `A> 0 1 0 1 1 0 0` | 6 | 1 of 6 cells wrong, 58 times | `counterexample_validStack4_AL0_nil_00_11_halts` |

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "No lone 1 is born in the rule-102 bulk": shows that form alone cannot prove it. These are DeepMind's own counterexamples: tapes inside the set of tapes they reason with that do halt. So the form of the tape alone cannot prove this condition; a proof has to use the sizes that occur in the run. Here all their shapes hold 1 0 0 at the head, the hole that our halts-iff names.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Chaotic 1dCA-like in bouncer.
- Newer tracker: Someone reported a proof. We have not verified it.

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^13.7 steps (trusted).
