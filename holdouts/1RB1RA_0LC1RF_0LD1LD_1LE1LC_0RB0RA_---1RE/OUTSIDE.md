# What others know about 1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_HHH1RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_HHH1RE.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Halving Tower (2-Adic Stack). Their stated simulation reach: 10^337.9 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE`.
>
> In the **Halving Tower (2-Adic Stack)** family, the machine reduces to a 3-mode (`modeC`, `modeD`,
> `modeE`) single-zero-separated digit-stack system featuring parity-driven even-block drains
> (`modeC_even_replicate_drain`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_211
    ((init []) [target_tm]⊢⁺ evalStackCfg .modeD [] [(0, 0)])
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ((init []) [target_tm]⊢⁺ evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack211
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack211 cfg₀
stepStar_stepPlus
    {M : Machine Γ Λ} {c₁ c₂ c₃ : Cfg Γ Λ} (h₁ : c₁ [M]⊢* c₂) (h₂ : c₂ [M]⊢⁺ c₃) : c₁ [M]⊢⁺ c₃
shift_A_encRight
    (d : ℕ) (b : ℕ) (u : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) (Z : tape) : (((encU (u :: U) Z) {{A}}> (encRight ((d, b) :: R))) [target_tm]⊢⁺ CfgB ((u + d + 2) :: U) R Z)
scan_C_even
    (m : ℕ) (U : List ℕ) (d : ℕ) (R : List (ℕ × ℕ)) (Z : tape) : (((encU ((2 * m) :: U) Z) <{{C}} (encRight ((d, 0) :: R))) [target_tm]⊢* CfgC U ((d + 2 * m, 0) :: R) Z)
scan_C_odd
    (m : ℕ) (U : List ℕ) (d : ℕ) (R : List (ℕ × ℕ)) (Z : tape) : (((encU ((2 * m + 1) :: U) Z) <{{C}} (encRight ((d, 0) :: R))) [target_tm]⊢⁺ CfgE U ((d + 2 * m + 2, 0) :: R) Z)
step_B_zero
    (v b : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) (Z : tape) : ∃ cfg, ((CfgB (v :: U) ((0, b) :: R) Z) [target_tm]⊢⁺ cfg) ∧ (step target_tm cfg).isNone
step_B_succ
    (d b v : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) (Z : tape) : ((CfgB (v :: U) ((d + 1, b) :: R) Z) [target_tm]⊢⁺ CfgB (d :: (v + 2) :: U) R Z)
drain_B_prefix
    (R_pfx R_sfx : List (ℕ × ℕ)) (v : ℕ) (U : List ℕ) (Z : tape) : (∃ cfg, ((CfgB (v :: U) (R_pfx ++ R_sfx) Z) [target_tm]⊢⁺ cfg) ∧ (step target_tm cfg).isNone) ∨ (∃ v' U', ((CfgB (v :: U) (R_pfx ++ R_sfx) Z) [target_tm]⊢* CfgB (v' :: U') R_sfx Z) ∧ U'.length = U.length + R_pfx.length)
drain_B_any_last
    (R_pfx : List (ℕ × ℕ)) (d_last b_last v : ℕ) (U : List ℕ) (Z : tape) : (∃ cfg, ((CfgB (v :: U) (R_pfx ++ [(d_last, b_last)]) Z) [target_tm]⊢⁺ cfg) ∧ ExitCfg Z cfg) ∨ (∃ d' U_rest', d_last = d' + 1 ∧ ((CfgB (v :: U) (R_pfx ++ [(d_last, b_last)]) Z) [target_tm]⊢⁺ CfgB (d' :: U_rest') [] Z) ∧ U_rest'.length = U.length + R_pfx.length + 1)
step_E_zero
    (U : List ℕ) (R : List (ℕ × ℕ)) (Z : tape) : ((CfgE (0 :: U) R Z) [target_tm]⊢⁺ CfgB (0 :: U) R Z)
step_E_succ_nil
    (a : ℕ) (U : List ℕ) (Z : tape) : ((CfgE ((a + 1) :: U) [] Z) [target_tm]⊢⁺ CfgB (1 :: a :: U) [] Z)
step_C_zero
    (U : List ℕ) (R : List (ℕ × ℕ)) (Z : tape) : ((CfgC (0 :: U) R Z) [target_tm]⊢⁺ CfgE U ((0, 0) :: R) Z)
step_C_odd
    (m : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) (Z : tape) : ((CfgC ((2 * m + 1) :: U) R Z) [target_tm]⊢⁺ CfgC U ((2 * m, 0) :: R) Z)
step_C_even
    (m : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) (Z : tape) : ((CfgC ((2 * m + 2) :: U) R Z) [target_tm]⊢⁺ CfgE U ((2 * m + 2, 0) :: R) Z)
step_B_nil_zero
    (U : List ℕ) (Z : tape) : ((CfgB (0 :: U) [] Z) [target_tm]⊢⁺ CfgC U [] Z)
step_B_nil_even_succ
    (k : ℕ) (U : List ℕ) (Z : tape) : ((CfgB ((2 * k + 2) :: U) [] Z) [target_tm]⊢⁺ CfgC U [(2 * k + 1, 0)] Z)
step_B_nil_odd
    (k : ℕ) (U : List ℕ) (Z : tape) : ((CfgB ((2 * k + 1) :: U) [] Z) [target_tm]⊢⁺ CfgE U [(2 * k + 1, 0)] Z)
bounce_E_any_bottom
    (U_e : List ℕ) (d_top : ℕ) (R_pfx : List (ℕ × ℕ)) (d_last : ℕ) (Z : tape) : (∃ cfg, ((CfgE U_e (((d_top, 0) :: R_pfx) ++ [(d_last, 0)]) Z) [target_tm]⊢* cfg) ∧ ExitCfg Z cfg) ∨ (∃ d' U_rest', d_last = d' + 1 ∧ ((CfgE U_e (((d_top, 0) :: R_pfx) ++ [(d_last, 0)]) Z) [target_tm]⊢⁺ CfgB (d' :: U_rest') [] Z) ∧ U_rest'.length = U_e.length + R_pfx.length + 1)
bounce_C_any_bottom
    (U_c : List ℕ) (R_pfx : List (ℕ × ℕ)) (d_last : ℕ) (Z : tape) : (∃ cfg, ((CfgC U_c (R_pfx ++ [(d_last, 0)]) Z) [target_tm]⊢* cfg) ∧ ExitCfg Z cfg) ∨ (∃ d' U_rest', d_last = d' + 1 ∧ ((CfgC U_c (R_pfx ++ [(d_last, 0)]) Z) [target_tm]⊢⁺ CfgB (d' :: U_rest') [] Z) ∧ U_rest'.length = U_c.length + R_pfx.length)
close_B_nil_even
    (k : ℕ) (U_rest : List ℕ) (Z : tape) : (∃ cfg, ((CfgB ((2 * k) :: U_rest) [] Z) [target_tm]⊢⁺ cfg) ∧ ExitCfg Z cfg) ∨ (∃ U_next, ((CfgB ((2 * k) :: U_rest) [] Z) [target_tm]⊢⁺ CfgC U_next [] Z) ∧ U_next.length = U_rest.length)
close_B_nil_any
    (v : ℕ) (U_rest : List ℕ) (Z : tape) : (∃ cfg, ((CfgB (v :: U_rest) [] Z) [target_tm]⊢⁺ cfg) ∧ ExitCfg Z cfg) ∨ (∃ U_next, ((CfgB (v :: U_rest) [] Z) [target_tm]⊢⁺ CfgC U_next [] Z) ∧ U_next.length = U_rest.length)
close_C_nil_by_len
    (n : ℕ) : ∀ U : List ℕ, U.length = n → ∀ Z : tape, ∃ cfg, ((CfgC U [] Z) [target_tm]⊢* cfg) ∧ ExitCfg Z cfg
close_B_nil_total
    (v : ℕ) (U_rest : List ℕ) (Z : tape) : ∃ cfg, ((CfgB (v :: U_rest) [] Z) [target_tm]⊢⁺ cfg) ∧ ExitCfg Z cfg
close_B_any_R
    (v : ℕ) (U_rest : List ℕ) (R : List (ℕ × ℕ)) (Z : tape) : ∃ cfg, ((CfgB (v :: U_rest) R Z) [target_tm]⊢⁺ cfg) ∧ ExitCfg Z cfg
close_ModeD
    (L R : List (ℕ × ℕ)) : ∃ cfg, ((ModeD L R) [target_tm]⊢⁺ cfg) ∧ InModes cfg
close_ModeC
    (L R : List (ℕ × ℕ)) : ∃ cfg, ((ModeC L R) [target_tm]⊢⁺ cfg) ∧ InModes cfg
close_ModeE
    (L R : List (ℕ × ℕ)) : ∃ cfg, ((ModeE L R) [target_tm]⊢⁺ cfg) ∧ InModes cfg
mode_D_nonhalting
    (L R : List (ℕ × ℕ)) : ((ModeD L R) [target_tm]⊢⁺ ModeE L (bump R)) ∧ IsInStackSystem (ModeE L (bump R))
mode_C_nil_nil_nonhalting
    ((ModeC [] []) [target_tm]⊢⁺ ModeD [] []) ∧ IsInStackSystem (ModeD [] [])
mode_C_nil_nil_to_modeE
    ((ModeC [] []) [target_tm]⊢⁺ ModeE [] [(0, 0)]) ∧ IsInStackSystem (ModeE [] [(0, 0)])
mode_C_nonempty_nonhalting
    (a b : ℕ) (L' R : List (ℕ × ℕ)) : ∃ cfg', ((ModeC ((a, b) :: L') R) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
modeC_even_step
    (m b : ℕ) (L R : List (ℕ × ℕ)) : ((ModeC ((2 * m, b) :: L) R) [target_tm]⊢⁺ ModeC L ((2 * m, 0) :: R))
modeC_even_replicate_drain
    (k m : ℕ) (L R : List (ℕ × ℕ)) : ((ModeC (List.replicate k (2 * m, 0) ++ L) R) [target_tm]⊢* ModeC L (List.replicate k (2 * m, 0) ++ R))
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, (evalStackCfg m (x :: z :: L) R) [target_tm]⊢⁺ (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, (evalStackCfg m L (x :: z :: R)) [target_tm]⊢⁺ (evalStackCfg m' (f L) (g z :: R)))
step_E_succ_cons
    (a d b : ℕ) (U : List ℕ) (R : List (ℕ × ℕ)) (Z : tape) : ((CfgE ((a + 1) :: U) ((d, b) :: R) Z) [target_tm]⊢⁺ CfgB ((d + 2) :: a :: U) R Z)
close_B_nil_odd_cons
    (u₁ : ℕ) (k : ℕ) (U_tail : List ℕ) (Z : tape) : (∃ cfg, ((CfgB ((2 * k + 1) :: u₁ :: U_tail) [] Z) [target_tm]⊢⁺ cfg) ∧ ExitCfg Z cfg) ∨ (∃ U_next, ((CfgB ((2 * k + 1) :: u₁ :: U_tail) [] Z) [target_tm]⊢⁺ CfgC U_next [] Z) ∧ U_next.length = (u₁ :: U_tail).length)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
validStack211_step_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : ValidStack211 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (ValidStack211 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 1 0` | 1 | 1 of 1 cells wrong, 3,127,585 times | `step_B_zero` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "A jump leaves an unsafe remnant": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Chaotic Bell Class 3.
- Newer tracker: Chaotic. Screened only.
- Tracker: simulated to: 5.1e15 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^4,000 steps (trusted).
