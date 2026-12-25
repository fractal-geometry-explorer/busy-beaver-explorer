# What others know about 1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LEHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LEHHH.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Halving Tower (2-Adic Stack). Their stated simulation reach: 10^2.4 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---`.
>
> In the **Halving Tower (2-Adic Stack)** family, the machine enters a 5-mode (`mCR0`..`mCR4`)
> asymmetric pair-stack (`encStack1L` with single-`0` separators on the left, `encStack4R` with
> `0`-separators in `{1, 2, 3, 4}` on the right) parameterized by the boundary zero run.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
reachPlus_trans
    {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : c₂ [target_tm]⊢⁺ c₃) : c₁ [target_tm]⊢⁺ c₃
step_FwdC_nil
    (W : zB) : (FwdC [] W) [target_tm]⊢⁺ RetD [0] W
step_FwdC_0
    (Lp : List ℕ) (W : zB) : (FwdC (0 :: Lp) W) [target_tm]⊢⁺ FwdC Lp (tok0 (tok0 W))
step_FwdC_1
    (Lp : List ℕ) (W : zB) : (FwdC (1 :: Lp) W) [target_tm]⊢⁺ RetD (bumpO Lp) (tok01 W)
step_FwdC_ge2
    (a : ℕ) (Lp : List ℕ) (W : zB) : (FwdC ((a + 2) :: Lp) W) [target_tm]⊢⁺ FwdC (a :: Lp) (tok01 W)
step_RetD_tok0
    (M : List ℕ) (W : zB) : (RetD M (tok0 W)) [target_tm]⊢⁺ RetE (bumpO M) W
step_RetE_tok0
    (M : List ℕ) (W : zB) : (RetE M (tok0 W)) [target_tm]⊢⁺ RetF M W
step_RetF_tok0
    (M : List ℕ) (W : zB) : (RetF M (tok0 W)) [target_tm]⊢⁺ RetB (bumpO (bumpO M)) W
step_RetC_tok0
    (M : List ℕ) (W : zB) : (RetC M (tok0 W)) [target_tm]⊢⁺ RetD (0 :: M) W
step_RetB_tok0
    (M : List ℕ) (W : zB) : (RetB M (tok0 W)) [target_tm]⊢⁺ FwdC M (tok0 W)
step_RetA_tok0
    (M : List ℕ) (W : zB) : (RetA M (tok0 W)) [target_tm]⊢⁺ FwdC M (tok0 (tok1 W))
step_RetB0_tok0
    (M : List ℕ) (W : zB) : (RetB0 M (tok0 W)) [target_tm]⊢⁺ RetE (bumpO (bumpO M)) W
step_RetA0_tok0
    (M : List ℕ) (W : zB) : (RetA0 M (tok0 W)) [target_tm]⊢⁺ RetC (bumpO (bumpO M)) W
step_RetD_tok1
    (M : List ℕ) (W : zB) : (RetD M (tok1 W)) [target_tm]⊢⁺ RetB0 M W
step_RetB0_tok1
    (M : List ℕ) (W : zB) : (RetB0 M (tok1 W)) [target_tm]⊢⁺ RetA0 M W
step_RetE_tok1
    (M : List ℕ) (W : zB) : (RetE M (tok1 W)) [target_tm]⊢⁺ RetC M W
step_RetC_tok1
    (M : List ℕ) (W : zB) : (RetC M (tok1 W)) [target_tm]⊢⁺ FwdC M (tok0 (tok0 W))
step_RetF_tok1
    (M : List ℕ) (W : zB) : (RetF M (tok1 W)) [target_tm]⊢⁺ FwdC M (tok0 (tok0 W))
step_RetB_tok1
    (M : List ℕ) (W : zB) : (RetB M (tok1 W)) [target_tm]⊢⁺ RetA M W
step_FwdC_1_retC
    (Lp : List ℕ) (W : zB) : (FwdC (1 :: Lp) W) [target_tm]⊢⁺ RetC (bumpO (bumpO Lp)) W
step_mCR_0
    (Z : List ℕ) (Ot : List ℕ) : (FwdC (0 :: Ot) (encZ Z)) [target_tm]⊢⁺ FwdC Ot (encZ (push0Z (push0Z Z)))
step_FwdC_3_retB0
    (Lp : List ℕ) (W : zB) : (FwdC (3 :: Lp) W) [target_tm]⊢⁺ RetB0 (0 :: bumpO (bumpO Lp)) W
step_FwdC_add4
    (a : ℕ) (Lp : List ℕ) (W : zB) : (FwdC ((a + 4) :: Lp) W) [target_tm]⊢⁺ FwdC (a :: Lp) (tok01 (tok01 W))
step_RetC_tok01
    (M : List ℕ) (W : zB) : (RetC M (tok01 W)) [target_tm]⊢⁺ RetB0 (0 :: M) W
step_RetB0_0_tok01
    (M : List ℕ) (W : zB) : (RetB0 (0 :: M) (tok01 W)) [target_tm]⊢⁺ RetC (2 :: M) W
step_RetC_tok01_2
    (M : List ℕ) (W : zB) : (RetC M (tok01 (tok01 W))) [target_tm]⊢⁺ RetC (2 :: M) W
step_RetB0_0_tok01_2
    (M : List ℕ) (W : zB) : (RetB0 (0 :: M) (tok01 (tok01 W))) [target_tm]⊢⁺ RetB0 (0 :: 2 :: M) W
eval_FwdC_4k1
    (k : ℕ) (Lp : List ℕ) (W : zB) : (FwdC ((4 * k + 1) :: Lp) W) [target_tm]⊢⁺ RetC (List.replicate k 2 ++ bumpO (bumpO Lp)) W
eval_FwdC_4k3
    (k : ℕ) (Lp : List ℕ) (W : zB) : (FwdC ((4 * k + 3) :: Lp) W) [target_tm]⊢⁺ RetB0 (0 :: (List.replicate k 2 ++ bumpO (bumpO Lp))) W
step_FwdC_nil_tok01
    (W : zB) : (FwdC [] (tok01 W)) [target_tm]⊢⁺ RetC [1] W
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', ReachesPlus target_tm cfg cfg' ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 6170](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L6170): proved to halt together with `1RB1LE_0LC0RF_1RD0LB_1RE0RB_1RA0RC_1LB---`

## Wiki and community tracker

- Tracker class: Chaotic 1dCA-like in bouncer.
- Newer tracker: A bit-level cellular automaton with a controller: one sweep sends a word to its running XOR with an alternating bit. Exact on every round checked, not proved.
- Tracker: simulated to: 3.6e12 steps

## Used here

- DeepMind's map ran here for 293,601,279 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^13.0 steps (trusted).
