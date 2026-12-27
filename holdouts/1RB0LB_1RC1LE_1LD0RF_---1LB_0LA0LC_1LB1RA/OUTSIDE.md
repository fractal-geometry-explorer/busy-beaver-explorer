# What others know about 1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LB_1RC1LE_1LD0RF_HHH1LB_0LA0LC_1LB1RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LB_1RC1LE_1LD0RF_HHH1LB_0LA0LC_1LB1RA.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Segmented Multi-Region Half-Tape.
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA`,
> a 5-mode asymmetric `(1, 2)`-separator pair-stack (`dSym = 1, sSym = 0`) featuring an
> inductive buried-`000` walk automaton handling the `V6` turnaround.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack705
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack705 cfg₀
walk_C0_twos_plus
    (k : ℕ) (L : List (ℕ × ℕ)) (Z : tape) : (cfg_CE .C0 (List.replicate (k + 1) (2, 0) ++ L) Z) [target_tm]⊢⁺ (cfg_CE .C0 L (encRightWith (List.replicate (k + 1) (2, 0)) Z))
walk_E0_ones_plus
    (k : ℕ) (L : List (ℕ × ℕ)) (Z : tape) (hZ : Z.head = 1) : (cfg_CE .E0 (List.replicate (k + 1) (1, 0) ++ L) Z) [target_tm]⊢⁺ (cfg_CE .E0 L (encRightWith (List.replicate (k + 1) (0, 1)) Z))
walk_B01_zeros_plus
    (k : ℕ) (L : List (ℕ × ℕ)) (Z : tape) (hZ : Z.head = 1) : (cfg_B .B_01 L (encRightWith (List.replicate (k + 1) (0, 0)) Z)) [target_tm]⊢⁺ (cfg_B .B_01 (List.replicate (k + 1) (0, 0) ++ L) Z)
rule_C0_nil
    (Z : tape) : ∃ cfg_h, ((cfg_CE .C0 [] Z) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
rule_C0_zero
    (b : ℕ) (Lt : List (ℕ × ℕ)) (Z : tape) (hZ : Z.head = 1) : (cfg_CE .C0 ((0, b) :: Lt) Z) [target_tm]⊢⁺ (cfg_B .B_01 (bumpHead Lt) Z)
rule_C0_one
    (b : ℕ) (Lt : List (ℕ × ℕ)) (Z : tape) : (cfg_CE .C0 ((1, b) :: Lt) Z) [target_tm]⊢⁺ (cfg_CE .E0 Lt (encRightWith [(2, 0)] Z))
rule_C0_two
    (b : ℕ) (Lt : List (ℕ × ℕ)) (Z : tape) : (cfg_CE .C0 ((2, b) :: Lt) Z) [target_tm]⊢⁺ (cfg_CE .C0 Lt (encRightWith [(2, 0)] Z))
rule_C0_add_three
    (a b : ℕ) (Lt : List (ℕ × ℕ)) (Z : tape) : (cfg_CE .C0 ((a + 3, b) :: Lt) Z) [target_tm]⊢⁺ (cfg_CE .E0 ((a, 0) :: Lt) (encRightWith [(0, 0), (0, 0)] Z))
rule_E0_nil
    (Z : tape) (hZ : Z.head = 1) : (cfg_CE .E0 [] Z) [target_tm]⊢⁺ (cfg_B .B_full [] Z)
rule_E0_zero_nil
    (b : ℕ) (Z : tape) (hZ : Z.head = 1) : (cfg_CE .E0 [(0, b)] Z) [target_tm]⊢⁺ (cfg_B .B_01 [(0, 0)] Z)
rule_E0_one
    (b : ℕ) (Lt : List (ℕ × ℕ)) (Z : tape) (hZ : Z.head = 1) : (cfg_CE .E0 ((1, b) :: Lt) Z) [target_tm]⊢⁺ (cfg_CE .E0 Lt (encRightWith [(0, 1)] Z))
rule_E0_two
    (b : ℕ) (Lt : List (ℕ × ℕ)) (Z : tape) (hZ : Z.head = 1) : (cfg_CE .E0 ((2, b) :: Lt) Z) [target_tm]⊢⁺ (cfg_CE .C0 Lt (encRightWith [(0, 1)] Z))
rule_E0_add_three
    (a b : ℕ) (Lt : List (ℕ × ℕ)) (Z : tape) (hZ : Z.head = 1) : (cfg_CE .E0 ((a + 3, b) :: Lt) Z) [target_tm]⊢⁺ (cfg_B .B_full ((0, 0) :: (a, 0) :: Lt) Z)
step_00_once_reaches
    (b : BTag) (M : List (ℕ × ℕ)) (Z : tape) (hZ : Z.head = 1) : (cfg_B b M (encRightWith [(0, 0)] Z)) [target_tm]⊢⁺ (cfg_B (step_00_once b M).1 (step_00_once b M).2 Z)
step_00_twice_reaches
    (b : BTag) (M : List (ℕ × ℕ)) (Z : tape) (hZ : Z.head = 1) : (cfg_B b M (encRightWith [(0, 0), (0, 0)] Z)) [target_tm]⊢⁺ (cfg_B (step_00_twice b M).1 (step_00_twice b M).2 Z)
step_01_once_reaches
    (b : BTag) (M : List (ℕ × ℕ)) (Z : tape) (hZ : Z.head = 1) : (cfg_B b M (encRightWith [(0, 1)] Z)) [target_tm]⊢⁺ (cfg_B (step_01_once b M).1 (step_01_once b M).2 Z)
step_01_twice_reaches
    (b : BTag) (M : List (ℕ × ℕ)) (Z : tape) (hZ : Z.head = 1) : (cfg_B b M (encRightWith [(0, 1), (0, 1)] Z)) [target_tm]⊢⁺ (cfg_B (step_01_twice b M).1 (step_01_twice b M).2 Z)
rule_B20_full_nil
    (Z : tape) (hZ : Z.head = 1) : (cfg_B .B_full [] (encRightWith [(2, 0)] Z)) [target_tm]⊢⁺ (cfg_B .B_full [(0, 0), (3, 0)] Z)
rule_B20_full_zero
    (b0 : ℕ) (m_lt : List (ℕ × ℕ)) (Z : tape) (hZ : Z.head = 1) : (cfg_B .B_full ((0, b0) :: m_lt) (encRightWith [(2, 0)] Z)) [target_tm]⊢⁺ (cfg_CE .C0 m_lt (encRightWith [(0, 1), (0, 1)] Z))
z000_exit_full
    (M R_tail : List (ℕ × ℕ)) : (cfg_B .B_full M (Z_000 R_tail)) [target_tm]⊢⁺ (cfg_M2 M ((1, 1) :: R_tail))
z000_exit_01
    (M R_tail : List (ℕ × ℕ)) : (cfg_B .B_01 M (Z_000 R_tail)) [target_tm]⊢⁺ (cfg_M_C0 ((0, 0) :: M) (bumpN 3 R_tail))
z000_exit_1
    (M R_tail : List (ℕ × ℕ)) : (cfg_B .B_1 M (Z_000 R_tail)) [target_tm]⊢⁺ (cfg_M_C0 (bumpN 3 M) (bumpN 3 R_tail))
z000_turnaround
    (M R_tail : List (ℕ × ℕ)) : ∃ cfg', ((cfg_CE .E0 M (Z_000 R_tail)) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
step_M_C0_two
    (b : ℕ) (Lt R : List (ℕ × ℕ)) : (cfg_M_C0 ((2, b) :: Lt) R) [target_tm]⊢⁺ cfg_M_C0 Lt ((2, 0) :: ensureNonEmpty R)
drain_M_C0_twos
    (k : ℕ) : ∀ (L R : List (ℕ × ℕ)), (cfg_M_C0 (push20_705 (k + 1) L) R) [target_tm]⊢⁺ cfg_M_C0 L (push20_705 (k + 1) (ensureNonEmpty R))
step_M_E0_one
    (b : ℕ) (Lt R : List (ℕ × ℕ)) : (cfg_M_E0 ((1, b) :: Lt) R) [target_tm]⊢⁺ cfg_M_E0 Lt ((0, 1) :: ensureNonEmpty R)
drain_M_E0_ones
    (k : ℕ) : ∀ (L R : List (ℕ × ℕ)), (cfg_M_E0 (push10_705 (k + 1) L) R) [target_tm]⊢⁺ cfg_M_E0 L (push01_705 (k + 1) (ensureNonEmpty R))
step_M_B01_zero_s0
    (L : List (ℕ × ℕ)) (p : ℕ × ℕ) (R2 : List (ℕ × ℕ)) : (cfg_M_B01 L ((0, 0) :: p :: R2)) [target_tm]⊢⁺ cfg_M_B01 ((0, 0) :: L) (p :: R2)
drain_M_B01_zeros
    (k : ℕ) : ∀ (L : List (ℕ × ℕ)) (p : ℕ × ℕ) (R2 : List (ℕ × ℕ)), (cfg_M_B01 L (push00_705 (k + 1) (p :: R2))) [target_tm]⊢⁺ cfg_M_B01 (push00_705 (k + 1) L) (p :: R2)
mode_M_E0_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_M_E0 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_M_C0_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hL : L ≠ []) : ∃ cfg', ((cfg_M_C0 L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
m2_zero_sep_nonhalting
    (L R_sub : List (ℕ × ℕ)) : ∃ cfg', ((cfg_M2_zero L R_sub) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_M_Bf_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hsafe : SafeMBf705 R) : ∃ cfg', ((cfg_M_Bf L R) [target_tm]⊢⁺ cfg') ∧ ValidStack705 cfg'
mode_M_B01_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hsafe : SafeMB01_705 R) : ∃ cfg', ((cfg_M_B01 L R) [target_tm]⊢⁺ cfg') ∧ ValidStack705 cfg'
mode_M2_safe_nonhalting
    (L R : List (ℕ × ℕ)) (hsafe : SafeM2_705 R) : ∃ cfg', ((cfg_M2 L R) [target_tm]⊢⁺ cfg') ∧ ValidStack705 cfg'
mode_M_C0_nil_halts
    (R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_M_C0 [] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
mode_M_C0_twos_nil_halts
    (k : ℕ) (R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_M_C0 (push20_705 (k + 1) []) R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
counterexample_validStack_M_E0_zero_one_halts
    ValidStack705 (cfg_M_E0 [(0, 0), (1, 0)] []) ∧ ∃ cfg', ((cfg_M_E0 [(0, 0), (1, 0)] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
rule_E0_zero_cons
    (b a2 b2 : ℕ) (Lt : List (ℕ × ℕ)) (Z : tape) (hZ : Z.head = 1) : (cfg_CE .E0 ((0, b) :: (a2, b2) :: Lt) Z) [target_tm]⊢⁺ (cfg_CE .C0 ((a2 + 1, b2) :: Lt) Z)
rule_B20_01_cons
    (a_m b_m : ℕ) (M_tl : List (ℕ × ℕ)) (Z : tape) (hZ : Z.head = 1) : (cfg_B .B_01 ((a_m, b_m) :: M_tl) (encRightWith [(2, 0)] Z)) [target_tm]⊢⁺ (cfg_CE .C0 ((a_m + 1, b_m) :: M_tl) (encRightWith [(0, 0), (0, 0)] Z))
rule_B20_1_cons
    (a_m b_m : ℕ) (M_tl : List (ℕ × ℕ)) (Z : tape) (hZ : Z.head = 1) : (cfg_B .B_1 ((a_m, b_m) :: M_tl) (encRightWith [(2, 0)] Z)) [target_tm]⊢⁺ (cfg_B .B_01 ((3, 0) :: (a_m, b_m) :: M_tl) Z)
mode_M_C0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_M_C0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_M_E0_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_M_E0 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_M_Bf_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_M_Bf L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_M_B01_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_M_B01 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
m2_zero_sep_closed
    (L R_sub : List (ℕ × ℕ)) : ∃ cfg', ((cfg_M2_zero L R_sub) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
mode_M2_closed
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((cfg_M2 L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
validStack705_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack705 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack705 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 C> 0` | 1 | 1 of 1 cells wrong, 10,685,768 times | `rule_C0_nil`, `mode_M_C0_nil_halts` |
| `0 0 1 1 1 C> 0` | 5 | 1 of 5 cells wrong, 2,591,411 times | `mode_M_C0_twos_nil_halts` |
| `0 0 1 1 0 1 E> 0` | 8 | 1 of 6 cells wrong, 2,584,702 times | `counterexample_validStack_M_E0_zero_one_halts` |
| `0 0 1 1 1 0 1 1 1 C> 0` | 9 | 1 of 9 cells wrong, 1,259 times; always the cell 8 to the left | `mode_M_C0_twos_nil_halts` |
| `0 0 1 1 1 0 1 1 1 0 1 1 1 C> 0` | 13 | 2 of 13 cells wrong, 1,255 times | `mode_M_C0_twos_nil_halts` |
| `0 0 1 1 1 0 1 1 1 0 1 1 1 0 1 1 1 C> 0` | 17 | 3 of 17 cells wrong, 3,541 times | `mode_M_C0_twos_nil_halts` |
| `0 0 1 1 1 0 1 1 1 0 1 1 1 0 1 1 1 0 1 1 1 C> 0` | 21 | 4 of 21 cells wrong, 1,320 times | `mode_M_C0_twos_nil_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Spaghetti.
- Newer tracker: Tangled, chaotic tape. No structure that helps a proof yet.
- Tracker: simulated to: 1.1e13 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^11.6 steps (trusted).
