# What others know about 1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LFHHH_1RA1RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LFHHH_1RA1RB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^2.7 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB`
> (https://wiki.bbchallenge.org/wiki/1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB).
>
> From `init []`, the machine enters a 4-mode (`BR`, `FL`, `AL`, `CR`) single-zero-separated
> digit-stack system (`AllZeroSep`) closed under left/right sweep contractions and weight-bounded
> turnarounds.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
init_to_AL1
    (init [] : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_AL1 [] [0]
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ((init []) [target_tm]⊢⁺ evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
step_FwdA_nil
    (W : tape) : (FwdA [] W) [target_tm]⊢⁺ RetB [0] W
step_FwdA_0
    (L : List ℕ) (W : tape) : (FwdA (0 :: L) W) [target_tm]⊢⁺ FwdF L (tok10 W)
step_FwdA_1
    (L : List ℕ) (W : tape) : (FwdA (1 :: L) W) [target_tm]⊢⁺ RetB (inc1 L) (tok10 W)
step_FwdA_ge2
    (a : ℕ) (L : List ℕ) (W : tape) : (FwdA ((a + 2) :: L) W) [target_tm]⊢⁺ FwdA (a :: L) (tok10 W)
step_FwdF_nil
    (W : tape) : (FwdF [] W) [target_tm]⊢⁺ RetB [0] (tok1 W)
step_FwdF_0
    (L : List ℕ) (W : tape) : (FwdF (0 :: L) W) [target_tm]⊢⁺ FwdA L (tok1 (tok1 W))
step_FwdF_succ
    (a : ℕ) (L : List ℕ) (W : tape) : (FwdF ((a + 1) :: L) W) [target_tm]⊢⁺ FwdF (a :: L) (tok1 W)
step_RetB_tok10
    (L : List ℕ) (W : tape) : (RetB L (tok10 W)) [target_tm]⊢⁺ RetC (inc1_2 L) W
step_RetC_tok10
    (L : List ℕ) (W : tape) : (RetC L (tok10 W)) [target_tm]⊢⁺ RetB (0 :: L) W
step_RetE_tok10
    (L : List ℕ) (W : tape) : (RetE L (tok10 W)) [target_tm]⊢⁺ RetC (inc1_3 L) W
step_RetB_tok1
    (L : List ℕ) (W : tape) : (RetB L (tok1 W)) [target_tm]⊢⁺ RetB (inc1 L) W
step_RetC_tok1
    (L : List ℕ) (W : tape) : (RetC L (tok1 W)) [target_tm]⊢⁺ RetA L W
step_RetE_tok1
    (L : List ℕ) (W : tape) : (RetE L (tok1 W)) [target_tm]⊢⁺ RetB (inc1_2 L) W
step_RetA_tok1
    (L : List ℕ) (W : tape) : (RetA L (tok1 W)) [target_tm]⊢⁺ FwdF L (tok10 W)
step_RetB_tok0
    (L : List ℕ) (W : tape) : (RetB L (tok0 W)) [target_tm]⊢⁺ RetC (inc1 L) W
step_RetC_tok0
    (L : List ℕ) (W : tape) : (RetC L (tok0 W)) [target_tm]⊢⁺ RetD (inc1 L) W
step_RetD_tok0
    (L : List ℕ) (W : tape) : (RetD L (tok0 W)) [target_tm]⊢⁺ RetE L W
step_RetE_tok0
    (L : List ℕ) (W : tape) : (RetE L (tok0 W)) [target_tm]⊢⁺ FwdA L (tok1 (tok1 W))
step_RetA_tok0
    (L : List ℕ) (W : tape) : (RetA L (tok0 W)) [target_tm]⊢⁺ RetB (0 :: L) W
step_BR1_nil
    (L : List ℕ) : (cfg_BR1 L []) [target_tm]⊢⁺ cfg_CR1 (inc1 L) []
step_BR1_0
    (L R' : List ℕ) : (cfg_BR1 L (0 :: R')) [target_tm]⊢⁺ cfg_CR1 (inc1_2 L) R'
step_BR1_succ
    (L : List ℕ) (b : ℕ) (R' : List ℕ) : (cfg_BR1 L ((b + 1) :: R')) [target_tm]⊢⁺ cfg_BR1 (inc1 L) (b :: R')
close_BR1
    (L R : List ℕ) : ∃ cfg, ((cfg_BR1 L R) [target_tm]⊢⁺ cfg) ∧ (IsInStackSystem cfg ∨ (step target_tm cfg).isNone)
step_FL1_nil
    (R : List ℕ) : (cfg_FL1 [] R) [target_tm]⊢⁺ cfg_BR1 [0] (inc1 R)
step_FL1_0
    (L' R : List ℕ) : (cfg_FL1 (0 :: L') R) [target_tm]⊢⁺ cfg_AL1 L' (inc1_2 R)
step_FL1_succ
    (a : ℕ) (L' R : List ℕ) : (cfg_FL1 ((a + 1) :: L') R) [target_tm]⊢⁺ cfg_FL1 (a :: L') (inc1 R)
close_FL1
    (L R : List ℕ) : ∃ cfg, ((cfg_FL1 L R) [target_tm]⊢⁺ cfg) ∧ (IsInStackSystem cfg ∨ (step target_tm cfg).isNone)
step_AL1_nil
    (R : List ℕ) : (cfg_AL1 [] R) [target_tm]⊢⁺ cfg_BR1 [0] R
step_AL1_0
    (L' R : List ℕ) : (cfg_AL1 (0 :: L') R) [target_tm]⊢⁺ cfg_FL1 L' (0 :: R)
step_AL1_1
    (L' R : List ℕ) : (cfg_AL1 (1 :: L') R) [target_tm]⊢⁺ cfg_BR1 (inc1 L') (0 :: R)
step_AL1_ge2
    (a : ℕ) (L' R : List ℕ) : (cfg_AL1 ((a + 2) :: L') R) [target_tm]⊢⁺ cfg_AL1 (a :: L') (0 :: R)
close_AL1
    (L R : List ℕ) : ∃ cfg, ((cfg_AL1 L R) [target_tm]⊢⁺ cfg) ∧ (IsInStackSystem cfg ∨ (step target_tm cfg).isNone)
step_CR1_nil
    (L : List ℕ) : (cfg_CR1 L []) [target_tm]⊢⁺ cfg_AL1 (inc1 L) [1]
step_CR1_0
    (L R' : List ℕ) : (cfg_CR1 L (0 :: R')) [target_tm]⊢⁺ cfg_BR1 (0 :: L) R'
step_CR1_ge2
    (L : List ℕ) (b : ℕ) (R' : List ℕ) : (cfg_CR1 L ((b + 2) :: R')) [target_tm]⊢⁺ cfg_FL1 L (0 :: b :: R')
step_CR1_1_entry
    (L R' : List ℕ) : (cfg_CR1 L (1 :: R')) [target_tm]⊢⁺ FwdF L (tok1 (tok0 (tok0 (enc1 R'))))
step_RetE_enc1_nil
    (L : List ℕ) : (RetE L (enc1 [])) [target_tm]⊢⁺ cfg_AL1 L [1]
stepStar_refl
    (c : Cfg (Fin 2) (Fin 6)) : c [target_tm]⊢* c
step_FwdA_1_retC
    (L : List ℕ) (W : tape) : (FwdA (1 :: L) W) [target_tm]⊢⁺ RetC (inc1_3 L) W
step_FwdA_2
    (L : List ℕ) (W : tape) : (FwdA (2 :: L) W) [target_tm]⊢⁺ FwdF L (tok10 (tok10 W))
step_FwdA_3_retB
    (L : List ℕ) (W : tape) : (FwdA (3 :: L) W) [target_tm]⊢⁺ RetB (0 :: inc1_3 L) W
step_FwdA_add4
    (a : ℕ) (L : List ℕ) (W : tape) : (FwdA ((a + 4) :: L) W) [target_tm]⊢⁺ FwdA (a :: L) (tok10 (tok10 W))
step_RetB_tok10_2
    (L : List ℕ) (W : tape) : (RetB (0 :: L) (tok10 (tok10 W))) [target_tm]⊢⁺ RetB (0 :: 2 :: L) W
step_RetC_tok10_2
    (L : List ℕ) (W : tape) : (RetC L (tok10 (tok10 W))) [target_tm]⊢⁺ RetC (2 :: L) W
step_RetE_tok10_2
    (L : List ℕ) (W : tape) : (RetE L (tok10 (tok10 W))) [target_tm]⊢⁺ RetB (0 :: inc1_3 L) W
stepStar_FwdF_drain
    (a : ℕ) (L : List ℕ) (W : tape) : (FwdF (a :: L) W) [target_tm]⊢* FwdF (0 :: L) ((tok1^[a]) W)
stepStar_RetB_tok1
    (n : ℕ) (b : ℕ) (L : List ℕ) (W : tape) : (RetB (b :: L) ((tok1^[n]) W)) [target_tm]⊢* RetB ((b + n) :: L) W
stepStar_RetB_zero_tok1
    (n : ℕ) (L : List ℕ) (W : tape) : (RetB (0 :: L) ((tok1^[n]) W)) [target_tm]⊢* RetB (n :: L) W
step_RetB_d_tok10_2
    (d : ℕ) (M : List ℕ) (W : tape) : (RetB (d :: M) (tok10 (tok10 W))) [target_tm]⊢⁺ RetB (0 :: (d + 2) :: M) W
step_FwdF_nil_retB
    (W : tape) : (FwdF [] W) [target_tm]⊢⁺ RetB [1] W
eval_zero
    (L : List ℕ) (h0 : wtC L = 0) : (∀ W, ∃ M, ((FwdA L W) [target_tm]⊢⁺ RetB (0 :: M) W) ∧ wtC M = 0 ∧ elen M = elen L) ∧ (∀ W, ∃ b M, ((FwdF L W) [target_tm]⊢⁺ RetB (b :: M) W) ∧ wtC ((b + 2) :: M) = 0 ∧ elen ((b + 2) :: M) = elen L + 1)
step_RetD_enc1_nil
    (L : List ℕ) : (RetD L (enc1 [])) [target_tm]⊢⁺ cfg_AL1 L [1]
step_RetE_tok1_succ
    {c : Cfg (Fin 2) (Fin 6)} (n : ℕ) (L : List ℕ) (W : tape) (h : c [target_tm]⊢⁺ RetE L ((tok1^[n + 1]) W)) : c [target_tm]⊢⁺ RetB (inc1_2 L) ((tok1^[n]) W)
eval_RetC_tok1_reaches
    (n : ℕ) : ∀ {c0 : Cfg (Fin 2) (Fin 6)} (M : List ℕ) (W : tape), (c0 [target_tm]⊢⁺ RetC M ((tok1^[n]) W)) → ReachesRetA c0 W ∧ (n % 2 = 0 → ReachesRet c0 W)
close_CR1
    (L R : List ℕ) : ∃ cfg, ((cfg_CR1 L R) [target_tm]⊢⁺ cfg) ∧ (IsInStackSystem cfg ∨ (step target_tm cfg).isNone)
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, (evalStackCfg m (x :: z :: L) R) [target_tm]⊢⁺ (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, (evalStackCfg m L (x :: z :: R)) [target_tm]⊢⁺ (evalStackCfg m' (f L) (g z :: R)))
step_RetE_enc1_cons
    (L : List ℕ) (c : ℕ) (R'' : List ℕ) : (RetE L (enc1 (c :: R''))) [target_tm]⊢⁺ cfg_BR1 (inc1 L) (c :: R'')
stepPlus_FwdF_cons
    (a : ℕ) (L : List ℕ) (W : tape) : (FwdF (a :: L) W) [target_tm]⊢⁺ FwdA L ((tok1^[a + 2]) W)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/RWLAccHaltv3.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWLAccHaltv3.v): the same table started in another state.

## Wiki and community tracker

- Wiki: no wiki page of its own; mentioned on the page 1RB0RE 0RC--- 1LD1LE 1LE1LD 1RF0LC 1RA1RF.
- Wiki pages that name it (export of 17 November 2026): [1RB0RE 0RC--- 1LD1LE 1LE1LD 1RF0LC 1RA1RF](https://wiki.bbchallenge.org/wiki/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF).
- Tracker class: Chaotic 1dCA-like in bell.
- Newer tracker: Others have worked on it or discussed it.

## Used here

- DeepMind's map ran here for 201,326,591 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^13.0 steps (trusted).
