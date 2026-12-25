# What others know about 1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_HHH1RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_HHH1RA.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^288.2 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA`.
>
> Bounded-digit RLE unary-binary counter closed under mod-4 `BR` peels
> (`rule_BR_add_four_zero`/`one`/`two`/`three`), `rule_B_ones_add_two`, and `rule_C_ones`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_to_cfg_B
    (init []) [target_tm]⊢⁺ (cfg_B [0] [])
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List ℕ), ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a)
rule_A_nil
    (L : List ℕ) : (cfg_A L []) [target_tm]⊢⁺ (cfg_B (bumpHead L) [])
rule_B_nil
    (L : List ℕ) : (cfg_B L []) [target_tm]⊢⁺ (cfg_C (bumpHead L) [])
rule_B_zero
    (L R : List ℕ) : (cfg_B L (0 :: R)) [target_tm]⊢⁺ (cfg_BR (0 :: bumpHead L) R)
rule_B_one
    (L R : List ℕ) : (cfg_B L (1 :: R)) [target_tm]⊢⁺ (cfg_B (0 :: bumpHead L) R)
rule_B_add_two
    (L R : List ℕ) (d : ℕ) : (cfg_B L ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_BR (0 :: bumpHead L) (d :: R))
rule_BR_nil
    (L : List ℕ) : (cfg_BR L []) [target_tm]⊢⁺ (cfg_C (bumpHead L) [])
rule_BR_zero
    (L R : List ℕ) : (cfg_BR L (0 :: R)) [target_tm]⊢⁺ (cfg_E (bumpHead L) R)
rule_BR_one
    (L R : List ℕ) : (cfg_BR L (1 :: R)) [target_tm]⊢⁺ (cfg_C (bumpHead (bumpHead L)) R)
rule_BR_two
    (L R : List ℕ) : (cfg_BR L (2 :: R)) [target_tm]⊢⁺ (cfg_BR (0 :: bumpHead (bumpHead L)) R)
rule_BR_three
    (L R : List ℕ) : (cfg_BR L (3 :: R)) [target_tm]⊢⁺ (cfg_B (0 :: bumpHead (bumpHead L)) R)
rule_BR_add_four
    (L R : List ℕ) (d : ℕ) : (cfg_BR L ((d + 4) :: R)) [target_tm]⊢⁺ (cfg_BR (0 :: bumpHead (bumpHead L)) (d :: R))
rule_C_nil
    (R : List ℕ) : (cfg_C [] R) [target_tm]⊢⁺ (cfg_A [] (bumpHead R))
rule_C_zero_nil
    (R : List ℕ) : (cfg_C [0] R) [target_tm]⊢⁺ (cfg_BR [2] (bumpHead R))
rule_C_one
    (L R : List ℕ) : (cfg_C (1 :: L) R) [target_tm]⊢⁺ (cfg_C L (0 :: bumpHead R))
rule_C_two
    (L R : List ℕ) : (cfg_C (2 :: L) R) [target_tm]⊢⁺ (cfg_B (bumpHead (bumpHead (bumpHead L))) (bumpHead R))
rule_C_add_three
    (L R : List ℕ) (a : ℕ) : (cfg_C ((a + 3) :: L) R) [target_tm]⊢⁺ (cfg_B (0 :: a :: L) (bumpHead R))
rule_E_nil
    (L : List ℕ) : ((cfg_E L []) [target_tm]⊢⁺ (cfg_Halt_E L)) ∧ (step target_tm (cfg_Halt_E L)).isNone
rule_E_zero
    (L R : List ℕ) : (cfg_E L (0 :: R)) [target_tm]⊢⁺ (cfg_A (bumpHead (bumpHead L)) R)
rule_E_nil_one
    (R : List ℕ) : (cfg_E [] (1 :: R)) [target_tm]⊢⁺ (cfg_C [3] R)
rule_E_nil_add_two
    (R : List ℕ) (d : ℕ) : (cfg_E [] ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_B [2] (d :: R))
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z :: R)))
rule_BR_add_four_all
    (L R : List ℕ) (d k : ℕ) : (cfg_BR L ((4 * k + d) :: R)) [target_tm]⊢* (cfg_BR ((fun L => 0 :: bumpHead (bumpHead L))^[k] L) (d :: R))
rule_BR_add_four_all_step
    (L R : List ℕ) (d k : ℕ) : (cfg_BR L ((d + 4 * k + 4) :: R)) [target_tm]⊢⁺ (cfg_BR ((fun L => 0 :: bumpHead (bumpHead L))^[k] (0 :: bumpHead (bumpHead L))) (d :: R))
rule_C_ones_all
    (L R : List ℕ) (k : ℕ) : (cfg_C (List.replicate k 1 ++ L) R) [target_tm]⊢* (cfg_C L (stepC1Right k R))
rule_B_ones_all
    (L R : List ℕ) (k : ℕ) : (cfg_B L (List.replicate k 1 ++ R)) [target_tm]⊢* (cfg_B ((fun L => 0 :: bumpHead L)^[k] L) R)
rule_C_ones_nil
    (R : List ℕ) (k : ℕ) : (cfg_C (List.replicate k 1) R) [target_tm]⊢⁺ (cfg_A [] (bumpHead (stepC1Right k R)))
rule_C_ones_two
    (L R : List ℕ) (k : ℕ) : (cfg_C (List.replicate k 1 ++ 2 :: L) R) [target_tm]⊢⁺ (cfg_B (bumpHead (bumpHead (bumpHead L))) (bumpHead (stepC1Right k R)))
rule_C_ones_add_three
    (L R : List ℕ) (a k : ℕ) : (cfg_C (List.replicate k 1 ++ (a + 3) :: L) R) [target_tm]⊢⁺ (cfg_B (0 :: a :: L) (bumpHead (stepC1Right k R)))
rule_B_ones_nil
    (L : List ℕ) (k : ℕ) : (cfg_B L (List.replicate k 1)) [target_tm]⊢⁺ (cfg_C (bumpHead ((fun L => 0 :: bumpHead L)^[k] L)) [])
rule_B_ones_zero
    (L R : List ℕ) (k : ℕ) : (cfg_B L (List.replicate k 1 ++ 0 :: R)) [target_tm]⊢⁺ (cfg_BR (0 :: bumpHead ((fun L => 0 :: bumpHead L)^[k] L)) R)
rule_BR_add_four_zero
    (L R : List ℕ) (k : ℕ) : (cfg_BR L ((4 * k) :: R)) [target_tm]⊢⁺ (cfg_E (bumpHead ((fun L => 0 :: bumpHead (bumpHead L))^[k] L)) R)
rule_BR_add_four_one
    (L R : List ℕ) (k : ℕ) : (cfg_BR L ((4 * k + 1) :: R)) [target_tm]⊢⁺ (cfg_C (bumpHead (bumpHead ((fun L => 0 :: bumpHead (bumpHead L))^[k] L))) R)
rule_BR_add_four_two
    (L R : List ℕ) (k : ℕ) : (cfg_BR L ((4 * k + 2) :: R)) [target_tm]⊢⁺ (cfg_BR (0 :: bumpHead (bumpHead ((fun L => 0 :: bumpHead (bumpHead L))^[k] L))) R)
rule_BR_add_four_three
    (L R : List ℕ) (k : ℕ) : (cfg_BR L ((4 * k + 3) :: R)) [target_tm]⊢⁺ (cfg_B (0 :: bumpHead (bumpHead ((fun L => 0 :: bumpHead (bumpHead L))^[k] L))) R)
rule_B_ones_add_two
    (L R : List ℕ) (d k : ℕ) : (cfg_B L (List.replicate k 1 ++ (d + 2) :: R)) [target_tm]⊢⁺ (cfg_BR (0 :: bumpHead ((fun L => 0 :: bumpHead L)^[k] L)) (d :: R))
rule_C_ones_zero_nil
    (R : List ℕ) (k : ℕ) : (cfg_C (List.replicate k 1 ++ [0]) R) [target_tm]⊢⁺ (cfg_BR [2] (bumpHead (stepC1Right k R)))
counterexample_E_0_10_halts
    ValidStack212 .E [0] [10] ∧ ((cfg_E [0] [10]) [target_tm]⊢⁺ (cfg_Halt_E [111])) ∧ (step target_tm (cfg_Halt_E [111])).isNone
rule_A_cons
    (L R : List ℕ) (d : ℕ) : (cfg_A L (d :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead L) (d :: R))
rule_C_zero_cons
    (L R : List ℕ) (c : ℕ) : (cfg_C (0 :: c :: L) R) [target_tm]⊢⁺ (cfg_BR (0 :: c :: L) (bumpHead R))
rule_E_cons_one
    (L R : List ℕ) (a : ℕ) : (cfg_E (a :: L) (1 :: R)) [target_tm]⊢⁺ (cfg_C (1 :: a :: L) R)
rule_E_cons_add_two
    (L R : List ℕ) (a d : ℕ) : (cfg_E (a :: L) ((d + 2) :: R)) [target_tm]⊢⁺ (cfg_B (0 :: a :: L) (d :: R))
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone)
validStack212_closed
    (m : StackMode) (L R : List ℕ) (hv : ValidStack212 m L R) (h_not_br_zero_only : m = .BR → R ≠ [0]) : ∃ m' L' R', ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ ValidStack212 m' L' R'
rule_C_ones_zero_cons
    (L R : List ℕ) (c k : ℕ) : (cfg_C (List.replicate k 1 ++ 0 :: c :: L) R) [target_tm]⊢⁺ (cfg_BR (0 :: c :: L) (bumpHead (stepC1Right k R)))
e_cons_one_to_C
    (L R : List ℕ) (a : ℕ) : (cfg_E (a :: L) (1 :: R)) [target_tm]⊢⁺ (cfg_C (a :: L) (0 :: bumpHead R))
e_ones_cons_one_to_C
    (L R : List ℕ) (k : ℕ) : (cfg_E (List.replicate (k + 1) 1 ++ L) (1 :: R)) [target_tm]⊢⁺ (cfg_C L (stepC1Right (k + 2) R))
e_zero_to_BR_cons
    (L R : List ℕ) (d : ℕ) : (cfg_E L (0 :: d :: R)) [target_tm]⊢⁺ (cfg_BR (bumpHead (bumpHead (bumpHead L))) (d :: R))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `E> 0 0` | 1 | 1 of 1 cells wrong, 23,244 times | `rule_E_nil` |
| `0 0 1 E> 0 1 1 0 1 0 0` | 40 | 1 of 9 cells wrong, 6 times; always the cell 2 to the left | `counterexample_E_0_10_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 9279](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L9279): proved to halt together with `1RB0LE_1LB1RC_1RF1RD_1LA0RA_1LC1LD_---1RA`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m188](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m188)

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: Short lists of counters, with the main rules known. Slightly changed tapes do halt, so a proof has to use what the real run keeps.
- Tracker: simulated to: 3.2e78 steps

## Used here

- DeepMind's map ran here for 54,525,951 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^934.8 steps (trusted).
