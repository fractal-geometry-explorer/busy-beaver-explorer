# What others know about 1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RDHHH_1RA1RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RDHHH_1RA1RD.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^306.7 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    ((init []) [target_tm]⊢⁺ evalCfg s₀)
reachesPlus_trans_star
    {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} (h1 : c₁ [target_tm]⊢⁺ c₂) (h2 : c₂ [target_tm]⊢* c₃) : c₁ [target_tm]⊢⁺ c₃
reachesPlus_to_star
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : c₁ [target_tm]⊢⁺ c₂) : c₁ [target_tm]⊢* c₂
ms_A1
    (l r : zB) : (l {{sA}}> (1 >> r)) [target_tm]⊢* (l <{{sA}} (0 >> r))
ms_A0
    (l r : zB) : (l {{sA}}> (0 >> r)) [target_tm]⊢* ((1 >> l) {{sB}}> r)
ms_retA1
    (l r : zB) : ((1 >> l) <{{sA}} r) [target_tm]⊢* (l <{{sA}} (0 >> r))
ms_F0
    (l r : zB) : (l {{sF}}> (0 >> r)) [target_tm]⊢* ((1 >> l) {{sA}}> r)
ms_F1
    (l r : zB) : (l {{sF}}> (1 >> r)) [target_tm]⊢* ((1 >> l) {{sD}}> r)
ms_B1
    (l r : zB) : (l {{sB}}> (1 >> r)) [target_tm]⊢* ((1 >> l) {{sF}}> r)
ms_B0
    (l r : zB) : (l {{sB}}> (0 >> r)) [target_tm]⊢* ((0 >> l) {{sC}}> r)
ms_B00
    (l r : zB) : (l {{sB}}> (0 >> 0 >> r)) [target_tm]⊢* (l <{{sA}} (1 >> 0 >> r))
ms_B01_enter
    (l r : zB) : (l {{sB}}> (0 >> 1 >> r)) [target_tm]⊢* ((1 >> 0 >> l) {{sE}}> r)
ms_ret01
    (l r : zB) : ((1 >> 0 >> l) <{{sA}} (0 >> r)) [target_tm]⊢* (l <{{sA}} (0 >> 1 >> 0 >> r))
ms_D0
    (l r : zB) : (l {{sD}}> (0 >> r)) [target_tm]⊢* (l <{{sA}} (1 >> r))
ms_D1
    (l r : zB) : (l {{sD}}> (1 >> r)) [target_tm]⊢* ((0 >> l) {{sB}}> r)
ms_D10
    (l r : zB) : (l {{sD}}> (1 >> 0 >> r)) [target_tm]⊢* ((0 >> 0 >> l) {{sC}}> r)
ms_D11_enter
    (l r : zB) : (l {{sD}}> (1 >> 1 >> r)) [target_tm]⊢* ((1 >> 0 >> l) {{sF}}> r)
ms_D100_enter
    (l r : zB) : (l {{sD}}> (1 >> 0 >> 0 >> r)) [target_tm]⊢* ((1 >> 1 >> 1 >> l) {{sA}}> r)
ms_ret111
    (l r : zB) : ((1 >> 1 >> 1 >> l) <{{sA}} r) [target_tm]⊢* (l <{{sA}} (0 >> 0 >> 0 >> r))
ms_D101_enter
    (l r : zB) : (l {{sD}}> (1 >> 0 >> 1 >> r)) [target_tm]⊢* ((1 >> 0 >> 0 >> l) {{sE}}> r)
ms_mid001
    (l r : zB) : ((1 >> 0 >> 0 >> l) <{{sA}} (0 >> r)) [target_tm]⊢* ((1 >> 0 >> 1 >> l) {{sE}}> (0 >> r))
ms_ret101
    (l r : zB) : ((1 >> 0 >> 1 >> l) <{{sA}} (0 >> r)) [target_tm]⊢* (l <{{sA}} (0 >> 0 >> 1 >> 0 >> r))
ms_E0
    (l r : zB) : (l {{sE}}> (0 >> r)) [target_tm]⊢* ((0 >> l) {{sD}}> r)
ms_E00_enter
    (l r : zB) : (l {{sE}}> (0 >> 0 >> r)) [target_tm]⊢* ((1 >> 1 >> l) {{sF}}> r)
ms_ret11
    (l r : zB) : ((1 >> 1 >> l) <{{sA}} r) [target_tm]⊢* (l <{{sA}} (0 >> 0 >> r))
ms_E01
    (l r : zB) : (l {{sE}}> (0 >> 1 >> r)) [target_tm]⊢* ((0 >> 0 >> l) {{sB}}> r)
ms_E010
    (l r : zB) : (l {{sE}}> (0 >> 1 >> 0 >> r)) [target_tm]⊢* ((0 >> 0 >> 0 >> l) {{sC}}> r)
ms_E011_enter
    (l r : zB) : (l {{sE}}> (0 >> 1 >> 1 >> r)) [target_tm]⊢* ((1 >> 0 >> 0 >> l) {{sF}}> r)
ms_E0100_enter
    (l r : zB) : (l {{sE}}> (0 >> 1 >> 0 >> 0 >> r)) [target_tm]⊢* ((1 >> 1 >> 1 >> 0 >> l) {{sA}}> r)
ms_ret0111
    (l r : zB) : ((1 >> 1 >> 1 >> 0 >> l) <{{sA}} (0 >> r)) [target_tm]⊢* (l <{{sA}} (0 >> 1 >> 0 >> 0 >> 0 >> r))
ms_E0101_enter
    (l r : zB) : (l {{sE}}> (0 >> 1 >> 0 >> 1 >> r)) [target_tm]⊢* ((1 >> 0 >> 0 >> 0 >> l) {{sE}}> r)
ms_mid0001
    (l r : zB) : ((1 >> 0 >> 0 >> 0 >> l) <{{sA}} (0 >> r)) [target_tm]⊢* ((1 >> 0 >> 1 >> 0 >> l) {{sE}}> (0 >> r))
ms_ret0101
    (l r : zB) : ((1 >> 0 >> 1 >> 0 >> l) <{{sA}} (0 >> r)) [target_tm]⊢* (l <{{sA}} (0 >> 1 >> 0 >> 1 >> 0 >> r))
runBox5F_sound
    ∀ (k : ℕ) (q : Q5) (u : List (Fin 2)), u.length ≤ k → ∀ (z : ℕ) (ts : List LTok) (r : zB), z ≤ cap (qToFin q) → match runBox5F k q u with | none => BoxGoal r ((zL z ts) {{qToFin q}}> (u +> r)) | some u' => ((zL z ts) {{qToFin q}}> (u +> r)) [target_tm]⊢* ((zL z ts) <{{sA}} (u' +> r))
runBox5_sound
    (q : Q5) (u : List (Fin 2)) (z : ℕ) (ts : List LTok) (r : zB) (hz : z ≤ cap (qToFin q)) : match runBox5 q u with | none => BoxGoal r ((zL z ts) {{qToFin q}}> (u +> r)) | some u' => ((zL z ts) {{qToFin q}}> (u +> r)) [target_tm]⊢* ((zL z ts) <{{sA}} (u' +> r))
ms_default_shift_00
    (t : zB) : (default <{{sA}} (0 >> 0 >> t)) [target_tm]⊢* (default <{{sA}} (0 >> 1 >> 0 >> t))
ms_default_A0
    (t : zB) : (default <{{sA}} t) [target_tm]⊢* ((zL 0 [.t1]) {{sB}}> t)
ms_default_retA1
    (t : zB) : ((zL 0 [.t1]) <{{sA}} t) [target_tm]⊢* (default <{{sA}} (0 >> t))
step_default_pair_odd
    (q : ℕ) (u : List (Fin 2)) (r : zB) : match iterBox5 .E (2 ^ q) u with | none => BoxGoal r (default <{{sA}} ((pair01 (2 * q + 1) ++ u) +> r)) | some u' => (default <{{sA}} ((pair01 (2 * q + 1) ++ u) +> r)) [target_tm]⊢* (default <{{sA}} ((pair01 (2 * q + 2) ++ u') +> r))
step_default_pair_even
    (q : ℕ) (t : List (Fin 2)) (r : zB) : BoxGoal r (default <{{sA}} ((pair01 (2 * q + 2) ++ (0 :: t)) +> r)) ∨ (∃ t', t'.length = t.length ∧ (default <{{sA}} ((pair01 (2 * q + 2) ++ (0 :: t)) +> r)) [target_tm]⊢* (default <{{sA}} ((pair01 (2 * (q + 1) + 1) ++ (0 :: t')) +> r)))
sweep_left_stack_exits
    (ts : List LTok) (u : List (Fin 2)) (r : zB) : (∃ cfg', (((zL 0 ts) <{{sA}} (u +> r)) [target_tm]⊢* cfg') ∧ (step target_tm cfg').isNone) ∨ (∃ (q' : Fin 6) (z' : ℕ) (ts' : List LTok), (((zL 0 ts) <{{sA}} (u +> r)) [target_tm]⊢* ((zL z' ts') {{q'}}> r)) ∧ z' ≤ cap q' ∧ (q' = sC → 1 ≤ z'))
mkState_of_right_exit
    (q : Fin 6) (z : ℕ) (ts : List LTok) (hz : z ≤ cap q) (hC : q = sC → 1 ≤ z) : ∃ s' : SegState, ((zL z ts) {{q}}> default) [target_tm]⊢* evalCfg s'
finish_from_A1
    (z : ℕ) (hz : z ≤ 2) (ts : List LTok) {c₀ : Cfg (Fin 2) (Fin 6)} (hplus : c₀ [target_tm]⊢⁺ ((zL z ts) <{{sA}} (1 >> default))) : ∃ cfg', (c₀ [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
ms_B_to_A1
    (l : zB) : (l {{sB}}> default) [target_tm]⊢⁺ (l <{{sA}} (1 >> default))
ms_C_to_A1
    (l : zB) : ((0 >> l) {{sC}}> default) [target_tm]⊢⁺ (l <{{sA}} (1 >> default))
ms_D_to_A1
    (l : zB) : (l {{sD}}> default) [target_tm]⊢⁺ (l <{{sA}} (1 >> default))
segmented_step_sound
    (m : SegMode) (d : ℕ) (ts : List LTok) (_ : ValidSeg (m, d, ts)) : ∃ cfg', ((evalCfg (m, d, ts)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Looks like a binary shift-overflow counter. No exact rule found by 3e8 steps.
- Tracker: simulated to: 1e114 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^160.3 steps (trusted).
- DeepMind states a deeper reach (10^306.7).
