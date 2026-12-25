# What others know about 1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_0RC0LE_1RD0RF_1LBHHH_1LB1LE_1RA0LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RF_0RC0LE_1RD0RF_1LBHHH_1LB1LE_1RA0LC.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Interleaved Multi-Separator Pair-Stack. Their stated simulation reach: 10^2.7 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC`,
> a 4-mode (`BL`, `BB`, `AR`, `AB`) asymmetric `(2, 1)`-separator pair-stack
> (`dSym = 1, sSym = 0`). The unbounded multi-pass inner transducer over an intermediate
> right stack of `MItem` entries (`encM`) is closed by lexicographic induction (`close_AR_B`)
> on a conserved slot budget (`slotsL_rec + slotsM`) and the strictly decreasing
> reverse-lexicographic rank `lexVal` (`revVal_lt_pow`). Anchors its 3-machine E1 family.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack219
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack219 cfg₀
stepPlus_stepPlus
    {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ} (h₁ : c₁ [M]⊢⁺ c₂) (h₂ : c₂ [M]⊢⁺ c₃) : c₁ [M]⊢⁺ c₃
cyc_L_E_1_11_11_1
    (k : ℕ) (l r : tape) : (([1] ^ k +> l) <{{E}} r) [target_tm]⊢* (l <{{E}} (([1] ^ k) +> r))
step_BL_even
    (a b : ℕ) (hb : b % 2 = 0) (L : List (ℕ × ℕ)) (Z : tape) : ((encLeft ((a, b) :: L)) <{{B}} Z) [target_tm]⊢⁺ ((encLeft L) <{{B}} (([1] ^ (a + 1)) +> (0 >> Z)))
step_BL_odd
    (a b : ℕ) (hb : b % 2 = 1) (L : List (ℕ × ℕ)) (Z : tape) : ((encLeft ((a, b) :: L)) <{{B}} Z) [target_tm]⊢⁺ ⟨some B, ⟨0, encLeft L, ([1] ^ (a + 1)) +> (0 >> Z)⟩⟩
step_BB_zero
    (L : List (ℕ × ℕ)) (Z : tape) : ⟨some B, ⟨0, encLeft L, 1 >> 0 >> Z⟩⟩ [target_tm]⊢⁺ ((encLeft ((0, 1) :: L)) {{A}}> Z)
step_BB_succ
    (d : ℕ) (L : List (ℕ × ℕ)) (Z : tape) : ⟨some B, ⟨0, encLeft L, ([1] ^ (d + 2)) +> (0 >> Z)⟩⟩ [target_tm]⊢⁺ ((encLeft ((0, 0) :: L)) <{{B}} (([1] ^ (d + 1)) +> (0 >> Z)))
step_AR_zero
    (L : List (ℕ × ℕ)) (Z : tape) : ((encLeft L) {{A}}> (1 >> 0 >> Z)) [target_tm]⊢⁺ ((encLeft (bumpHead (bumpHead L))) {{A}}> Z)
step_AR_one
    (L : List (ℕ × ℕ)) (Z : tape) : ((encLeft L) {{A}}> (1 >> 1 >> 0 >> Z)) [target_tm]⊢⁺ ⟨some A, ⟨0, encLeft ((0, 0) :: L), Z⟩⟩
step_AR_plus2
    (d : ℕ) (L : List (ℕ × ℕ)) (Z : tape) : ((encLeft L) {{A}}> (([1] ^ (d + 3)) +> (0 >> Z))) [target_tm]⊢⁺ ((encLeft ((0, 0) :: L)) {{A}}> (([1] ^ (d + 1)) +> (0 >> Z)))
step_BB_succ_BL
    (d : ℕ) (L : List (ℕ × ℕ)) (Z : tape) : ⟨some B, ⟨0, encLeft L, ([1] ^ (d + 2)) +> (0 >> Z)⟩⟩ [target_tm]⊢⁺ ((encLeft L) <{{B}} (1 >> 0 >> (([1] ^ (d + 1)) +> (0 >> Z))))
step_EL_even
    (a b : ℕ) (hb : b % 2 = 0) (L : List (ℕ × ℕ)) (Z : tape) : ((encLeft ((a, b) :: L)) <{{E}} (0 >> Z)) [target_tm]⊢⁺ ((encLeft L) <{{B}} (([1] ^ (a + 2)) +> (0 >> Z)))
step_EL_odd
    (a b : ℕ) (hb : b % 2 = 1) (L : List (ℕ × ℕ)) (Z : tape) : ((encLeft ((a, b) :: L)) <{{E}} (0 >> Z)) [target_tm]⊢⁺ ⟨some B, ⟨0, encLeft L, ([1] ^ (a + 2)) +> (0 >> Z)⟩⟩
step_AB_to_EL
    (L : List (ℕ × ℕ)) (Z : tape) : ⟨some A, ⟨0, encLeft L, 1 >> Z⟩⟩ [target_tm]⊢⁺ ((encLeft (bumpHead L)) <{{E}} (0 >> Z))
step_AB_zero
    (L : List (ℕ × ℕ)) (Z : tape) : ⟨some A, ⟨0, encLeft L, 0 >> Z⟩⟩ [target_tm]⊢⁺ ⟨some B, ⟨0, encLeft (bumpHead L), Z⟩⟩
step_AB_run_zero
    (L : List (ℕ × ℕ)) (Z : tape) : ⟨some A, ⟨0, encLeft L, 1 >> 0 >> Z⟩⟩ [target_tm]⊢⁺ ((encLeft (bumpHead L)) <{{E}} (0 >> 0 >> Z))
step_AB_run_succ
    (d : ℕ) (L : List (ℕ × ℕ)) (Z : tape) : ⟨some A, ⟨0, encLeft L, ([1] ^ (d + 2)) +> (0 >> Z)⟩⟩ [target_tm]⊢⁺ ((encLeft (bumpHead L)) <{{E}} (0 >> (([1] ^ (d + 1)) +> (0 >> Z))))
step_BB_item_zero
    (L : List (ℕ × ℕ)) (Z : tape) : ⟨some B, ⟨0, encLeft L, 0 >> Z⟩⟩ [target_tm]⊢⁺ ((encLeft ((0, 0) :: L)) {{D}}> Z)
step_AR_two
    (L : List (ℕ × ℕ)) (Z : tape) : ((encLeft L) {{A}}> (([1] ^ 3) +> (0 >> Z))) [target_tm]⊢⁺ ((encLeft ((2, 0) :: L)) {{A}}> Z)
step_DR_zero
    (L : List (ℕ × ℕ)) (Z : tape) : ((encLeft L) {{D}}> (0 >> Z)) [target_tm]⊢⁺ ((encLeft L) <{{B}} (1 >> Z))
cfgAR_drain_run0_steps
    (k : ℕ) : ∀ (R' L : List (ℕ × ℕ)) (M : List MItem), (cfgAR R' L (List.replicate k (.run 0) ++ M)) [target_tm]⊢* cfgAR R' ((fun l => bumpHead (bumpHead l))^[k] L) M
cfgAR_peel2_run_steps
    (k : ℕ) : ∀ (R' L : List (ℕ × ℕ)) (d : ℕ) (M : List MItem), (cfgAR R' L (.run (d + 2 * k) :: M)) [target_tm]⊢* cfgAR R' ((fun l => (0, 0) :: l)^[k] L) (.run d :: M)
cfgBL_drain_even_steps
    (k : ℕ) (a : ℕ) : ∀ (R' L_rest : List (ℕ × ℕ)) (M : List MItem), (cfgBL R' (List.replicate k (a, 0) ++ L_rest) M) [target_tm]⊢* cfgBL R' L_rest (List.replicate k (.run a) ++ M)
mode_AB_nil_nonhalting
    (L : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .AB L []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AR_nil_nonhalting
    (L : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .AR L []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AR_head_zero_nonhalting
    (L R' : List (ℕ × ℕ)) (b : ℕ) : ∃ cfg', ((evalStackCfg .AR L ((0, b) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AR_head_one_nonhalting
    (L R' : List (ℕ × ℕ)) (b : ℕ) : ∃ cfg', ((evalStackCfg .AR L ((1, b) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AR_head_add2_nonhalting
    (L R' : List (ℕ × ℕ)) (d b : ℕ) : ∃ cfg', ((evalStackCfg .AR L ((d + 2, b) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_BB_head_zero_nonhalting
    (L R' : List (ℕ × ℕ)) (b : ℕ) : ∃ cfg', ((evalStackCfg .BB L ((0, b) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_BB_head_succ_nonhalting
    (L R' : List (ℕ × ℕ)) (d b : ℕ) : ∃ cfg', ((evalStackCfg .BB L ((d + 1, b) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_BL_head_even_nonhalting
    (a b : ℕ) (hb : b % 2 = 0) (L' R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .BL ((a, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_BL_head_odd_nonhalting
    (a b : ℕ) (hb : b % 2 = 1) (L' R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .BL ((a, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_BB_nil_nonhalting
    (L : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .BB L []) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_BB_all_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .BB L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_BL_nil_nonhalting
    (R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .BL [] R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_BL_all_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .BL L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AR_all_nonhalting
    (L R : List (ℕ × ℕ)) : ∃ cfg', ((evalStackCfg .AR L R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AB_nil_L_head_succ_nonhalting
    (R' : List (ℕ × ℕ)) (d b_R : ℕ) : ∃ cfg', ((evalStackCfg .AB [] ((d + 1, b_R) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AB_head_succ_even_nonhalting
    (a b_L : ℕ) (hb : b_L % 2 = 0) (L' R' : List (ℕ × ℕ)) (d b_R : ℕ) : ∃ cfg', ((evalStackCfg .AB ((a, b_L) :: L') ((d + 1, b_R) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AB_head_succ_odd_nonhalting
    (a b_L : ℕ) (hb : b_L % 2 = 1) (L' R' : List (ℕ × ℕ)) (d b_R : ℕ) : ∃ cfg', ((evalStackCfg .AB ((a, b_L) :: L') ((d + 1, b_R) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AB_head_succ_all_nonhalting
    (L R' : List (ℕ × ℕ)) (d b_R : ℕ) : ∃ cfg', ((evalStackCfg .AB L ((d + 1, b_R) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
mode_AB_nil_L_head_zero_nonhalting
    (R' : List (ℕ × ℕ)) (b_R : ℕ) : ∃ cfg', ((evalStackCfg .AB [] ((0, b_R) :: R')) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
step_empty_to_validStack219
    (m : StackMode) : ∃ cfg', ((evalStackCfg m [] []) [target_tm]⊢⁺ cfg') ∧ ValidStack219 cfg'
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
cfgBB_zero_cons_halts
    (L : List (ℕ × ℕ)) (d b : ℕ) (R'' : List (ℕ × ℕ)) : ∃ cfg', ((cfgBB ((d, b) :: R'') L [.zero]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
cfgAB_zero_zero_cons_halts
    (L : List (ℕ × ℕ)) (d b : ℕ) (R'' : List (ℕ × ℕ)) : ∃ cfg', ((cfgAB ((d, b) :: R'') L [.zero, .zero]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
cfgAR_one_zero_zero_cons_halts
    (L : List (ℕ × ℕ)) (d b : ℕ) (R'' : List (ℕ × ℕ)) : ∃ cfg', ((cfgAR ((d, b) :: R'') L [.run 1, .zero, .zero]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
validStack219_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack219 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack219 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 0 0 1` | 2 | 1 of 2 cells wrong, 5,344 times | `cfgBB_zero_cons_halts` |
| `A> 0 0 0 1` | 3 | 1 of 3 cells wrong, 12,414 times | `cfgAB_zero_zero_cons_halts` |
| `A> 1 1 0 0 0 1` | 7 | 1 of 5 cells wrong, 21,152 times | `cfgAR_one_zero_zero_cons_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "No inside 000 in the (1110)^n particle system": end of a case we reduce to. The shape is the halting word our reduction already ends in. It gives no reason why the run avoids it. Their shapes are the pattern 0 0 0 (1 0 0 for the third machine) and the same pattern met 7 steps later at the end of a runner.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: A bouncer over a periodic texture, with defects.
- Tracker: simulated to: 6.7e12 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^15.0 steps (trusted).
