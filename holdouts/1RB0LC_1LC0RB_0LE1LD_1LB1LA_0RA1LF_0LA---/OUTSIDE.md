# What others know about 1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LAHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^277.0 steps (7 December snapshot, method not stated).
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
    (l r : zB) : ((1 >> r) <{{sA}} l) [target_tm]⊢* ((0 >> r) {{sA}}> l)
ms_A0
    (l r : zB) : ((0 >> r) <{{sA}} l) [target_tm]⊢* (r <{{sB}} (1 >> l))
ms_retA1
    (l r : zB) : (r {{sA}}> (1 >> l)) [target_tm]⊢* ((0 >> r) {{sA}}> l)
ms_F0
    (l r : zB) : ((0 >> r) <{{sF}} l) [target_tm]⊢* (r <{{sA}} (1 >> l))
ms_F1
    (l r : zB) : ((1 >> r) <{{sF}} l) [target_tm]⊢* (r <{{sD}} (1 >> l))
ms_B1
    (l r : zB) : ((1 >> r) <{{sB}} l) [target_tm]⊢* (r <{{sF}} (1 >> l))
ms_B0
    (l r : zB) : ((0 >> r) <{{sB}} l) [target_tm]⊢* (r <{{sC}} (0 >> l))
ms_B00
    (l r : zB) : ((0 >> 0 >> r) <{{sB}} l) [target_tm]⊢* ((1 >> 0 >> r) {{sA}}> l)
ms_B01_enter
    (l r : zB) : ((0 >> 1 >> r) <{{sB}} l) [target_tm]⊢* (r <{{sE}} (1 >> 0 >> l))
ms_ret01
    (l r : zB) : ((0 >> r) {{sA}}> (1 >> 0 >> l)) [target_tm]⊢* ((0 >> 1 >> 0 >> r) {{sA}}> l)
ms_D0
    (l r : zB) : ((0 >> r) <{{sD}} l) [target_tm]⊢* ((1 >> r) {{sA}}> l)
ms_D1
    (l r : zB) : ((1 >> r) <{{sD}} l) [target_tm]⊢* (r <{{sB}} (0 >> l))
ms_D10
    (l r : zB) : ((1 >> 0 >> r) <{{sD}} l) [target_tm]⊢* (r <{{sC}} (0 >> 0 >> l))
ms_D11_enter
    (l r : zB) : ((1 >> 1 >> r) <{{sD}} l) [target_tm]⊢* (r <{{sF}} (1 >> 0 >> l))
ms_D100_enter
    (l r : zB) : ((1 >> 0 >> 0 >> r) <{{sD}} l) [target_tm]⊢* (r <{{sA}} (1 >> 1 >> 1 >> l))
ms_ret111
    (l r : zB) : (r {{sA}}> (1 >> 1 >> 1 >> l)) [target_tm]⊢* ((0 >> 0 >> 0 >> r) {{sA}}> l)
ms_D101_enter
    (l r : zB) : ((1 >> 0 >> 1 >> r) <{{sD}} l) [target_tm]⊢* (r <{{sE}} (1 >> 0 >> 0 >> l))
ms_mid001
    (l r : zB) : ((0 >> r) {{sA}}> (1 >> 0 >> 0 >> l)) [target_tm]⊢* ((0 >> r) <{{sE}} (1 >> 0 >> 1 >> l))
ms_ret101
    (l r : zB) : ((0 >> r) {{sA}}> (1 >> 0 >> 1 >> l)) [target_tm]⊢* ((0 >> 0 >> 1 >> 0 >> r) {{sA}}> l)
ms_E0
    (l r : zB) : ((0 >> r) <{{sE}} l) [target_tm]⊢* (r <{{sD}} (0 >> l))
ms_E00_enter
    (l r : zB) : ((0 >> 0 >> r) <{{sE}} l) [target_tm]⊢* (r <{{sF}} (1 >> 1 >> l))
ms_ret11
    (l r : zB) : (r {{sA}}> (1 >> 1 >> l)) [target_tm]⊢* ((0 >> 0 >> r) {{sA}}> l)
ms_E01
    (l r : zB) : ((0 >> 1 >> r) <{{sE}} l) [target_tm]⊢* (r <{{sB}} (0 >> 0 >> l))
ms_E010
    (l r : zB) : ((0 >> 1 >> 0 >> r) <{{sE}} l) [target_tm]⊢* (r <{{sC}} (0 >> 0 >> 0 >> l))
ms_E011_enter
    (l r : zB) : ((0 >> 1 >> 1 >> r) <{{sE}} l) [target_tm]⊢* (r <{{sF}} (1 >> 0 >> 0 >> l))
ms_E0100_enter
    (l r : zB) : ((0 >> 1 >> 0 >> 0 >> r) <{{sE}} l) [target_tm]⊢* (r <{{sA}} (1 >> 1 >> 1 >> 0 >> l))
ms_ret0111
    (l r : zB) : ((0 >> r) {{sA}}> (1 >> 1 >> 1 >> 0 >> l)) [target_tm]⊢* ((0 >> 1 >> 0 >> 0 >> 0 >> r) {{sA}}> l)
ms_E0101_enter
    (l r : zB) : ((0 >> 1 >> 0 >> 1 >> r) <{{sE}} l) [target_tm]⊢* (r <{{sE}} (1 >> 0 >> 0 >> 0 >> l))
ms_mid0001
    (l r : zB) : ((0 >> r) {{sA}}> (1 >> 0 >> 0 >> 0 >> l)) [target_tm]⊢* ((0 >> r) <{{sE}} (1 >> 0 >> 1 >> 0 >> l))
ms_ret0101
    (l r : zB) : ((0 >> r) {{sA}}> (1 >> 0 >> 1 >> 0 >> l)) [target_tm]⊢* ((0 >> 1 >> 0 >> 1 >> 0 >> r) {{sA}}> l)
runBox5F_sound
    ∀ (k : ℕ) (q : Q5) (u : List (Fin 2)), u.length ≤ k → ∀ (z : ℕ) (ts : List LTok) (r : zB), z ≤ cap (qToFin q) → match runBox5F k q u with | none => BoxGoal r ((u +> r) <{{qToFin q}} (zL z ts)) | some u' => ((u +> r) <{{qToFin q}} (zL z ts)) [target_tm]⊢* ((u' +> r) {{sA}}> (zL z ts))
runBox5_sound
    (q : Q5) (u : List (Fin 2)) (z : ℕ) (ts : List LTok) (r : zB) (hz : z ≤ cap (qToFin q)) : match runBox5 q u with | none => BoxGoal r ((u +> r) <{{qToFin q}} (zL z ts)) | some u' => ((u +> r) <{{qToFin q}} (zL z ts)) [target_tm]⊢* ((u' +> r) {{sA}}> (zL z ts))
ms_default_shift_00
    (t : zB) : ((0 >> 0 >> t) {{sA}}> default) [target_tm]⊢* ((0 >> 1 >> 0 >> t) {{sA}}> default)
ms_default_A0
    (t : zB) : (t {{sA}}> default) [target_tm]⊢* (t <{{sB}} (zL 0 [.t1]))
ms_default_retA1
    (t : zB) : (t {{sA}}> (zL 0 [.t1])) [target_tm]⊢* ((0 >> t) {{sA}}> default)
step_default_pair_odd
    (q : ℕ) (u : List (Fin 2)) (r : zB) : match iterBox5 .E (2 ^ q) u with | none => BoxGoal r (((pair01 (2 * q + 1) ++ u) +> r) {{sA}}> default) | some u' => (((pair01 (2 * q + 1) ++ u) +> r) {{sA}}> default) [target_tm]⊢* (((pair01 (2 * q + 2) ++ u') +> r) {{sA}}> default)
step_default_pair_even
    (q : ℕ) (t : List (Fin 2)) (r : zB) : BoxGoal r (((pair01 (2 * q + 2) ++ (0 :: t)) +> r) {{sA}}> default) ∨ (∃ t', t'.length = t.length ∧ (((pair01 (2 * q + 2) ++ (0 :: t)) +> r) {{sA}}> default) [target_tm]⊢* (((pair01 (2 * (q + 1) + 1) ++ (0 :: t')) +> r) {{sA}}> default))
sweep_left_stack_exits
    (ts : List LTok) (u : List (Fin 2)) (r : zB) : (∃ cfg', (((u +> r) {{sA}}> (zL 0 ts)) [target_tm]⊢* cfg') ∧ (step target_tm cfg').isNone) ∨ (∃ (q' : Fin 6) (z' : ℕ) (ts' : List LTok), (((u +> r) {{sA}}> (zL 0 ts)) [target_tm]⊢* (r <{{q'}} (zL z' ts'))) ∧ z' ≤ cap q' ∧ (q' = sC → 1 ≤ z'))
mkState_of_right_exit
    (q : Fin 6) (z : ℕ) (ts : List LTok) (hz : z ≤ cap q) (hC : q = sC → 1 ≤ z) : ∃ s' : SegState, (default <{{q}} (zL z ts)) [target_tm]⊢* evalCfg s'
finish_from_A1
    (z : ℕ) (hz : z ≤ 2) (ts : List LTok) {c₀ : Cfg (Fin 2) (Fin 6)} (hplus : c₀ [target_tm]⊢⁺ ((1 >> default) {{sA}}> (zL z ts))) : ∃ cfg', (c₀ [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
ms_B_to_A1
    (l : zB) : (default <{{sB}} l) [target_tm]⊢⁺ ((1 >> default) {{sA}}> l)
ms_C_to_A1
    (l : zB) : (default <{{sC}} (0 >> l)) [target_tm]⊢⁺ ((1 >> default) {{sA}}> l)
ms_D_to_A1
    (l : zB) : (default <{{sD}} l) [target_tm]⊢⁺ ((1 >> default) {{sA}}> l)
segmented_step_sound
    (m : SegMode) (d : ℕ) (ts : List LTok) (_ : ValidSeg (m, d, ts)) : ∃ cfg', ((evalCfg (m, d, ts)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 13170](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L13170): proved to halt together with `1LB1LE_1LC0RB_0LD1LA_0RE1LF_1RB0LC_0LE---`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Looks like a binary shift-overflow counter. No exact rule found by 3e8 steps.
- Tracker: simulated to: 1e125 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^149.8 steps (trusted).
- DeepMind states a deeper reach (10^277.0).
