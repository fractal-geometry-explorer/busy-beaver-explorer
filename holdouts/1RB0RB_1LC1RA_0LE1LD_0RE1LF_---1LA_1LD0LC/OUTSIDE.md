# What others know about 1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RB_1LC1RA_0LE1LD_0RE1LF_HHH1LA_1LD0LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RB_1LC1RA_0LE1LD_0RE1LF_HHH1LA_1LD0LC.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: 2nd-Order Stride-k Digit-Stack. Their stated simulation reach: 10^8.7 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC`.
>
> In the **2nd-Order Stride-k Digit-Stack** family, the machine enters a 4-mode (`A`, `B`, `CR`, `F`)
> single-zero-separated `1`-run digit-stack system (`encLeft1`, `encRight1`) in 1 raw step, with a
> 1-step closed stack invariant preserving mode side conditions.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_to_cfg_B
    (init []) [target_tm]⊢⁺ (cfg_B [0] [])
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List ℕ), ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a)
init_reaches_validStack718
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ IsInValidStack718System cfg₀
ab_walk_right
    (k : ℕ) (L : List ℕ) (r : tape) : ((encLeft1 L) {{A}}> (([1] ^ (2 * k)) +> r)) [target_tm]⊢* ((encLeft1 (List.replicate k 0 ++ L)) {{A}}> r)
fcd_walk_left
    (k : ℕ) (l : tape) (R : List ℕ) : ((l <+ ([1] ^ (3 * k))) <{{F}} (encRight1 R)) [target_tm]⊢* (l <{{F}} (encRight1 (List.replicate k 1 ++ R)))
rule_A_nil
    (L : List ℕ) : (cfg_A L []) [target_tm]⊢⁺ (cfg_B (bumpHead L) [])
rule_A_even
    (L R : List ℕ) (k : ℕ) : (cfg_A L ((2 * k) :: R)) [target_tm]⊢⁺ (cfg_A (List.replicate k 0 ++ bumpHead (bumpHead L)) R)
rule_A_one
    (L R : List ℕ) : (cfg_A L (1 :: R)) [target_tm]⊢⁺ (cfg_A (0 :: L) (bumpHead R))
rule_A_odd_succ
    (L R : List ℕ) (k : ℕ) : (cfg_A L ((2 * k + 3) :: R)) [target_tm]⊢⁺ (cfg_A (List.replicate k 0 ++ bumpHead (bumpHead L)) (0 :: bumpHead R))
rule_B_nil
    (R : List ℕ) : ((cfg_B [] R) [target_tm]⊢⁺ (cfg_Halt_B_nil R)) ∧ (step target_tm (cfg_Halt_B_nil R)).isNone
rule_B_zero
    (L R : List ℕ) : (cfg_B (0 :: L) R) [target_tm]⊢⁺ (cfg_A L (bumpHead (bumpHead R)))
rule_B_succ_mod0
    (L R : List ℕ) (k : ℕ) : (cfg_B ((3 * k + 1) :: L) R) [target_tm]⊢⁺ (cfg_F L (List.replicate k 1 ++ bumpHead (bumpHead (bumpHead R))))
rule_B_succ_mod1
    (L R : List ℕ) (k : ℕ) : (cfg_B ((3 * k + 2) :: L) R) [target_tm]⊢⁺ (cfg_CR L (List.replicate k 1 ++ bumpHead (bumpHead (bumpHead R))))
rule_B_succ_mod2
    (L R : List ℕ) (k : ℕ) : (cfg_B ((3 * k + 3) :: L) R) [target_tm]⊢⁺ (cfg_A L (0 :: (List.replicate k 1 ++ bumpHead (bumpHead (bumpHead R)))))
rule_CR_nil
    (R : List ℕ) : ((cfg_CR [] R) [target_tm]⊢⁺ (cfg_Halt_CR_nil R)) ∧ (step target_tm (cfg_Halt_CR_nil R)).isNone
rule_CR_zero
    (L R : List ℕ) : (cfg_CR (0 :: L) R) [target_tm]⊢⁺ (cfg_B (bumpHead (bumpHead (bumpHead L))) R)
rule_CR_one
    (L R : List ℕ) : (cfg_CR (1 :: L) R) [target_tm]⊢⁺ (cfg_A L (bumpHead (bumpHead (bumpHead (bumpHead R)))))
rule_CR_ge2
    (L R : List ℕ) (b : ℕ) : (cfg_CR ((b + 2) :: L) R) [target_tm]⊢⁺ (cfg_B (1 :: b :: L) R)
rule_F_nil
    (R : List ℕ) : (cfg_F [] R) [target_tm]⊢⁺ (cfg_A [] (bumpHead R))
rule_F_mod0
    (L R : List ℕ) (k : ℕ) : (cfg_F ((3 * k) :: L) R) [target_tm]⊢⁺ (cfg_F L (List.replicate k 1 ++ bumpHead (bumpHead R)))
rule_F_mod1
    (L R : List ℕ) (k : ℕ) : (cfg_F ((3 * k + 1) :: L) R) [target_tm]⊢⁺ (cfg_CR L (List.replicate k 1 ++ bumpHead (bumpHead R)))
rule_F_mod2
    (L R : List ℕ) (k : ℕ) : (cfg_F ((3 * k + 2) :: L) R) [target_tm]⊢⁺ (cfg_A L (0 :: (List.replicate k 1 ++ bumpHead (bumpHead R))))
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z :: R)))
rule_F_zeros_all
    (L R : List ℕ) (k : ℕ) : (cfg_F (List.replicate k 0 ++ L) R) [target_tm]⊢* (cfg_F L ((bumpHead ∘ bumpHead)^[k] R))
rule_A_zeros_all
    (L R : List ℕ) (k : ℕ) : (cfg_A L (List.replicate k 0 ++ R)) [target_tm]⊢* (cfg_A ((bumpHead ∘ bumpHead)^[k] L) R)
round_A_pair_ones
    (L R : List ℕ) : (cfg_A L (1 :: 1 :: R)) [target_tm]⊢⁺ (cfg_A (0 :: 2 :: L) R)
rule_A_even_ones_all
    (L R : List ℕ) (k : ℕ) : (cfg_A L (List.replicate (2 * k) 1 ++ R)) [target_tm]⊢* (cfg_A ((fun s => 0 :: 2 :: s)^[k] L) R)
accel_CR_ge2
    (L R : List ℕ) (b : ℕ) : (cfg_CR ((b + 2) :: L) R) [target_tm]⊢⁺ (cfg_F (b :: L) (bumpHead (bumpHead (bumpHead R))))
rule_F_zeros_nil
    (R : List ℕ) (k : ℕ) : (cfg_F (List.replicate k 0) R) [target_tm]⊢⁺ (cfg_A [] (bumpHead ((bumpHead ∘ bumpHead)^[k] R)))
rule_F_zeros_mod1
    (L R : List ℕ) (k m : ℕ) : (cfg_F (List.replicate k 0 ++ (3 * m + 1) :: L) R) [target_tm]⊢⁺ (cfg_CR L (List.replicate m 1 ++ bumpHead (bumpHead ((bumpHead ∘ bumpHead)^[k] R))))
rule_F_zeros_mod2
    (L R : List ℕ) (k m : ℕ) : (cfg_F (List.replicate k 0 ++ (3 * m + 2) :: L) R) [target_tm]⊢⁺ (cfg_A L (0 :: (List.replicate m 1 ++ bumpHead (bumpHead ((bumpHead ∘ bumpHead)^[k] R)))))
validStack718_steps_without_halt
    (m : StackMode) (L R : List ℕ) (hv : ValidStack718 m L R) (h_not_cr_nil : m = .CR → L ≠ []) : ∃ cfg', ((evalStackCfg1 m L R) [target_tm]⊢⁺ cfg') ∧ IsInValidStack718System cfg'
rule_F_threes_all
    (L R : List ℕ) (k : ℕ) : (cfg_F (List.replicate k 3 ++ L) R) [target_tm]⊢* (cfg_F L ((fun s => 1 :: bumpHead (bumpHead s))^[k] R))
accel_CR_ge2_valid
    (L R : List ℕ) (b : ℕ) : ((cfg_CR ((b + 2) :: L) R) [target_tm]⊢⁺ (cfg_F (b :: L) (bumpHead (bumpHead (bumpHead R))))) ∧ ValidStack718 .F (b :: L) (bumpHead (bumpHead (bumpHead R)))
rule_F_zeros_mod1_valid
    (L R : List ℕ) (k m : ℕ) : ((cfg_F (List.replicate k 0 ++ (3 * m + 1) :: L) R) [target_tm]⊢⁺ (cfg_CR L (List.replicate m 1 ++ bumpHead (bumpHead ((bumpHead ∘ bumpHead)^[k] R))))) ∧ ValidStack718 .CR L (List.replicate m 1 ++ bumpHead (bumpHead ((bumpHead ∘ bumpHead)^[k] R)))
rule_F_zeros_mod2_valid
    (L R : List ℕ) (k m : ℕ) : ((cfg_F (List.replicate k 0 ++ (3 * m + 2) :: L) R) [target_tm]⊢⁺ (cfg_A L (0 :: (List.replicate m 1 ++ bumpHead (bumpHead ((bumpHead ∘ bumpHead)^[k] R)))))) ∧ ValidStack718 .A L (0 :: (List.replicate m 1 ++ bumpHead (bumpHead ((bumpHead ∘ bumpHead)^[k] R))))
round_A_even_zeros_to_B_valid
    (L : List ℕ) (k : ℕ) : ((cfg_A L (List.replicate k 0)) [target_tm]⊢⁺ (cfg_B (bumpHead ((bumpHead ∘ bumpHead)^[k] L)) [])) ∧ ValidStack718 .B (bumpHead ((bumpHead ∘ bumpHead)^[k] L)) []
round_A_even_ones_to_B_valid
    (L : List ℕ) (k : ℕ) : ((cfg_A L (List.replicate (2 * k) 1)) [target_tm]⊢⁺ (cfg_B (bumpHead ((fun s => 0 :: 2 :: s)^[k] L)) [])) ∧ ValidStack718 .B (bumpHead ((fun s => 0 :: 2 :: s)^[k] L)) []
full_round_718_preserves_validStack718
    (d k : ℕ) : ((cfg_F (List.replicate k 0) [2 * d + 1]) [target_tm]⊢⁺ (cfg_B (bumpHead (List.replicate (d + k + 1) 0 ++ [1])) [])) ∧ ValidStack718 .B (bumpHead (List.replicate (d + k + 1) 0 ++ [1])) []
mode_B_safe_avoids_CR_nil
    (L R : List ℕ) (hsafe : SafeModeB718 L) : ∃ m' L' R', ((cfg_B L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R') ∧ ValidStack718 m' L' R' ∧ (m' = .CR → L' ≠ [])
mode_F_safe_avoids_CR_nil
    (L R : List ℕ) (hsafe : SafeModeF718 L) : ∃ m' L' R', ((cfg_F L R) [target_tm]⊢⁺ evalStackCfg1 m' L' R') ∧ ValidStack718 m' L' R' ∧ (m' = .CR → L' ≠ [])
validStack718_halt_CR_nil
    (d : ℕ) (R' : List ℕ) : ValidStack718 .CR [] (d :: R') ∧ ∃ cfg', ((cfg_CR [] (d :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack718_halt_B_singleton_mod1
    (k : ℕ) (R : List ℕ) : ValidStack718 .B [3 * k + 2] R ∧ ∃ cfg', ((cfg_B [3 * k + 2] R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack718_halt_F_singleton_mod1
    (k d : ℕ) (R' : List ℕ) : ValidStack718 .F [3 * k + 1] (d :: R') ∧ ∃ cfg', ((cfg_F [3 * k + 1] (d :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack718_halt_A_one_nil
    ValidStack718 .A [1] [] ∧ ∃ cfg', ((cfg_A [1] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem1 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone)
validStack718_closed
    (m : StackMode) (L R : List ℕ) (hv : ValidStack718 m L R) (h_not_cr_nil : m = .CR → L ≠ []) : ∃ m' L' R', ((evalStackCfg1 m L R) [target_tm]⊢⁺ (evalStackCfg1 m' L' R')) ∧ ValidStack718 m' L' R'
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 C> 0` | 1 | 1 of 1 cells wrong, 12,639 times | `rule_CR_nil`, `validStack718_halt_CR_nil` |
| `0 0 B> 0` | 2 | 1 of 2 cells wrong, 3,148 times | `rule_B_nil` |
| `0 0 1 1 F> 0` | 4 | 1 of 4 cells wrong, 9,462 times; always the cell 3 to the left | `validStack718_halt_F_singleton_mod1` |
| `0 0 1 1 A> 0 0` | 6 | 1 of 5 cells wrong, 2,376 times | `validStack718_halt_A_one_nil` |
| `0 0 1 1 1 B> 0` | 5 | 1 of 5 cells wrong, 2,374 times | `validStack718_halt_B_singleton_mod1` |
| `0 0 1 1 1 1 1 F> 0` | 7 | 1 of 7 cells wrong, 7,909 times | `validStack718_halt_F_singleton_mod1` |
| `0 0 1 1 1 1 1 1 B> 0` | 8 | 1 of 8 cells wrong, 1,194 times; always the cell 8 to the left | `validStack718_halt_B_singleton_mod1` |
| `0 0 1 1 1 1 1 1 1 1 F> 0` | 10 | 1 of 10 cells wrong, 388 times | `validStack718_halt_F_singleton_mod1` |

6 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 7677](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L7677): proved to halt together with `1LB1RF_1RC1LD_0RE1RA_1LB0LB_---1RD_1RA0RC`

## Wiki and community tracker

- Tracker class: Shift-overflow bouncer counter.
- Newer tracker: A wide shift-overflow bouncer counter.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 503,316,479 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^16.0 steps (trusted).
