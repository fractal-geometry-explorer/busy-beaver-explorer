# What others know about 1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RAHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^117,785 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> ### 7. Anchor `D`-Start Entry Trace (`step 0` → `step 216,867`: `(.pump, 1125, [(14, 0)])`)

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 2 longer or further statements are only in the file.

```text
initD_to_pump5
    (⟨some 3, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 6)) [src_tm]⊢⁺ cfgAR default (1 >> 0 >> (([1] ^ 5) +> default))
initD_reaches_s0
    (⟨some 3, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 6)) [src_tm]⊢⁺ evalCfg (.pump, 1125, [(14, 0)])
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
st_ar_0
    (l r : zB) : (cfgAR l (0 >> r)) [src_tm]⊢⁺ cfgBL (1 >> 0 >> l) r
st_ar_1
    (l r : zB) : (cfgAR l (1 >> 0 >> r)) [src_tm]⊢⁺ cfgAR (1 >> 0 >> l) r
st_ar_2
    (l r : zB) : (cfgAR l (1 >> 1 >> 0 >> r)) [src_tm]⊢⁺ cfgBL (0 >> 1 >> 0 >> l) (0 >> r)
st_ar_3
    (l r : zB) : (cfgAR l (1 >> 1 >> 1 >> r)) [src_tm]⊢⁺ cfgFL (1 >> 0 >> l) r
st_bl_10
    (l r : zB) : (cfgBL (1 >> 0 >> l) r) [src_tm]⊢⁺ cfgBL l (1 >> 1 >> r)
st_bl_cl
    (l r : zB) : (cfgBL l r) [src_tm]⊢⁺ cfgCL l (1 >> r)
st_cl_0
    (l r : zB) : (cfgCL (0 >> l) r) [src_tm]⊢⁺ cfgDL l (0 >> r)
st_cl_2_1
    (l r : zB) : (cfgCL (1 >> 1 >> l) (1 >> r)) [src_tm]⊢⁺ cfgFL l r
st_fl_10
    (l r : zB) : (cfgFL (1 >> 0 >> l) r) [src_tm]⊢⁺ cfgFL l (1 >> 0 >> r)
st_fl_dl
    (l r : zB) : (cfgFL l r) [src_tm]⊢⁺ cfgDL (0 >> l) (1 >> 0 >> r)
st_dl_3_halt
    (l r : zB) : (cfgDL (1 >> 1 >> 1 >> l) r) [src_tm]⊢⁺ cfgHalt l (0 >> 1 >> r)
st_dl_2_0
    (l r : zB) : (cfgDL (1 >> 1 >> 0 >> 0 >> l) r) [src_tm]⊢⁺ cfgFL l (1 >> r)
st_dl_2_1
    (l r : zB) : (cfgDL (1 >> 1 >> 0 >> 1 >> l) r) [src_tm]⊢⁺ cfgDL (1 >> l) (1 >> 0 >> 1 >> r)
st_dl_1_0
    (l r : zB) : (cfgDL (1 >> 0 >> 0 >> l) r) [src_tm]⊢⁺ cfgBL l (0 >> 1 >> r)
st_dl_1_1
    (l r : zB) : (cfgDL (1 >> 0 >> 1 >> l) r) [src_tm]⊢⁺ cfgAR l (1 >> r)
st_dl_0_1
    (l r : zB) : (cfgDL (0 >> 1 >> l) r) [src_tm]⊢⁺ cfgDL l (1 >> 0 >> r)
st_dl_000
    (l r : zB) : (cfgDL (0 >> 0 >> 0 >> l) r) [src_tm]⊢⁺ cfgAR l (1 >> r)
st_dl_001_0
    (l r : zB) : (cfgDL (0 >> 0 >> 1 >> l) (0 >> r)) [src_tm]⊢⁺ cfgAR (1 >> 1 >> l) r
st_dl_001_1
    (l r : zB) : (cfgDL (0 >> 0 >> 1 >> l) (1 >> 0 >> r)) [src_tm]⊢⁺ cfgBL (0 >> 1 >> 1 >> l) (0 >> r)
st_bl_empty
    (r : zB) : (cfgBL default r) [src_tm]⊢⁺ cfgAR default (1 >> 0 >> 1 >> r)
st_fl_empty
    (r : zB) : (cfgFL default r) [src_tm]⊢⁺ cfgAR default (([10] ^ 4) +> r)
st_ar_2_empty
    (r : zB) : (cfgAR default (1 >> 1 >> 0 >> r)) [src_tm]⊢⁺ cfgAR default (([10] ^ 4) +> r)
sweep_ar_10
    (n : ℕ) (l r : zB) : (cfgAR l (([10] ^ n) +> r)) [src_tm]⊢* cfgAR (([10] ^ n) +> l) r
sweep_bl_10
    (n : ℕ) (l r : zB) : (cfgBL (([10] ^ n) +> l) r) [src_tm]⊢* cfgBL l (([1] ^ (2 * n)) +> r)
sweep_fl_10
    (n : ℕ) (l r : zB) : (cfgFL (([10] ^ n) +> l) r) [src_tm]⊢* cfgFL l (([10] ^ n) +> r)
sweep_dl0_10
    (n : ℕ) (l r : zB) : (cfgDL (0 >> (([10] ^ n) +> l)) r) [src_tm]⊢* cfgDL (0 >> l) (([10] ^ n) +> r)
hub_c3_step
    (a c : ℕ) (r : zB) : (cfgAR default (([10] ^ a) +> (([1] ^ (c + 3)) +> r))) [src_tm]⊢⁺ cfgAR default (([10] ^ (a + 5)) +> (([1] ^ c) +> r))
hub_c3_iter
    (q a rem : ℕ) (r : zB) : (cfgAR default (([10] ^ a) +> (([1] ^ (3 * q + rem)) +> r))) [src_tm]⊢* cfgAR default (([10] ^ (a + 5 * q)) +> (([1] ^ rem) +> r))
hub_c0_step
    (a : ℕ) (r : zB) : (cfgAR default (([10] ^ a) +> (0 >> r))) [src_tm]⊢⁺ cfgAR default (1 >> 0 >> (([1] ^ (2 * a + 3)) +> r))
hub_bl_exit
    (M : ℕ) (r : zB) : (cfgBL (([10] ^ M) +> default) r) [src_tm]⊢⁺ cfgAR default (1 >> 0 >> (([1] ^ (2 * M + 1)) +> r))
hub_fl_exit
    (M : ℕ) (r : zB) : (cfgFL (([10] ^ M) +> default) r) [src_tm]⊢⁺ cfgAR default (([10] ^ (M + 4)) +> r)
hub_dl0_exit
    (M : ℕ) (r : zB) : (cfgDL (0 >> (([10] ^ (M + 1)) +> default)) r) [src_tm]⊢⁺ cfgAR default (([10] ^ (M + 4)) +> r)
step_ar_1_2_enter
    (a : ℕ) (B r : zB) : (cfgAR B (([10] ^ (a + 1)) +> (1 >> 1 >> 0 >> r))) [src_tm]⊢⁺ cfgAR (0 >> (([10] ^ a) +> B)) (1 >> 0 >> 1 >> 0 >> r)
step_ar0B_case2
    (a c : ℕ) (B r : zB) : (cfgAR (0 >> B) (([10] ^ a) +> (([1] ^ (c + 3)) +> (0 >> r)))) [src_tm]⊢⁺ cfgDL (0 >> 0 >> B) (([10] ^ (a + 2)) +> (([1] ^ c) +> (0 >> r)))
step_ar0B_case3
    (B r : zB) : (cfgAR (0 >> B) (1 >> 1 >> 0 >> r)) [src_tm]⊢⁺ cfgBL B (0 >> 1 >> 0 >> 1 >> 0 >> r)
step_bl_1a0B
    (a : ℕ) (B r : zB) : (cfgBL (([10] ^ a) +> (0 >> B)) (0 >> r)) [src_tm]⊢⁺ cfgDL B (0 >> (([1] ^ (2 * a + 1)) +> (0 >> r)))
step_fl_1a0B
    (a : ℕ) (B r : zB) : (cfgFL (([10] ^ a) +> (0 >> B)) r) [src_tm]⊢⁺ cfgDL (0 >> 0 >> B) (1 >> 0 >> (([10] ^ a) +> r))
step_dl00_1_on_1a0B_0
    (B r : zB) : (cfgDL (0 >> 0 >> 0 >> B) (1 >> 0 >> r)) [src_tm]⊢⁺ cfgAR B (1 >> 1 >> 0 >> r)
step_dl00_1_on_1a0B_1
    (B r : zB) : (cfgDL (0 >> 0 >> 1 >> 0 >> 0 >> B) (1 >> 0 >> r)) [src_tm]⊢⁺ cfgFL B (1 >> 0 >> 1 >> 0 >> r)
step_dl00_1_on_1a0B_2
    (B r : zB) : (cfgDL (0 >> 0 >> 1 >> 0 >> 1 >> 0 >> 0 >> B) (1 >> 0 >> r)) [src_tm]⊢⁺ cfgBL B (0 >> 1 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> r)
step_dl00_1_on_13B
    (B r : zB) : (cfgDL (0 >> 0 >> (([10] ^ 3) +> B)) (1 >> 0 >> r)) [src_tm]⊢⁺ cfgBL B (0 >> (([10] ^ 4) +> r))
step_dl00_1_on_1aB_ge3
    (m : ℕ) (B r : zB) : (cfgDL (0 >> 0 >> (([10] ^ (m + 3)) +> B)) (1 >> 0 >> r)) [src_tm]⊢⁺ cfgBL (([10] ^ m) +> B) (0 >> (([10] ^ 4) +> r))
step_dl1_on_1m0B_1
    (B r : zB) : (cfgDL (1 >> 0 >> 1 >> 0 >> 0 >> B) (1 >> 0 >> r)) [src_tm]⊢⁺ cfgDL B (0 >> (([10] ^ 3) +> r))
step_dl1_on_1m0B_ge2
    (m : ℕ) (B r : zB) : (cfgDL (1 >> 0 >> (([10] ^ (m + 2)) +> (0 >> B))) (1 >> 0 >> r)) [src_tm]⊢⁺ cfgDL B (0 >> (([1] ^ (2 * m + 3)) +> (0 >> (([10] ^ 2) +> r))))
step_bl_1bkB
    (b m : ℕ) (B r : zB) : (cfgBL (([10] ^ b) +> (([1] ^ (m + 2)) +> (0 >> B))) (0 >> r)) [src_tm]⊢⁺ cfgFL (([1] ^ m) +> (0 >> B)) (([1] ^ (2 * b)) +> (0 >> r))
step_fl_on_mB
    (m : ℕ) (B r : zB) : match m with | 0 => (cfgFL (0 >> B) r) [src_tm]⊢⁺ cfgDL (0 >> 0 >> B) (1 >> 0 >> r) | 1 => (cfgFL (1 >> 0 >> B) r) [src_tm]⊢⁺ cfgFL B (1 >> 0 >> r) | 2 => (cfgFL (1 >> 1 >> 0 >> B) r) [src_tm]⊢⁺ cfgDL (1 >> 0 >> B) (1 >> 0 >> 1 >> 0 >> r) | 3 => (cfgFL (1 >> 1 >> 1 >> 0 >> B) r) [src_tm]⊢⁺ cfgDL (1 >> 1 >> 0 >> B) (1 >> 0 >> 1 >> 0 >> r) | m' + 4 => ∃ c', ((cfgFL (([1] ^ (m' + 4)) +> (0 >> B)) r) [src_tm]⊢⁺ c') ∧ (step src_tm c').isNone
drainMod1_reaches
    (tail : List (ℕ × ℕ)) : ∀ a : ℕ, ∃ (m : SegMode) (a' : ℕ) (tail' : List (ℕ × ℕ)), (m = .hub0 ∨ m = .hub2) ∧ a ≤ a' ∧ blockSpan tail' ≤ blockSpan tail ∧ (cfgAR default (([10] ^ a) +> encBlocks tail)) [src_tm]⊢* evalCfg (m, a', tail')
drainFL_runs
    (R : List ℕ) : IsNorm R → ∀ M : ℕ, (∃ (M' : ℕ) (tail' : List ℕ), IsNorm tail' ∧ M ≤ M' ∧ spanR tail' ≤ spanR R ∧ (cfgAR default (([10] ^ M) +> encRuns R)) [src_tm]⊢* cfgAR default (([10] ^ M') +> (0 >> encRuns tail'))) ∨ (∃ (M' : ℕ) (rest' : List ℕ), IsNorm rest' ∧ M ≤ M' ∧ spanR rest' + 3 ≤ spanR R ∧ phiR rest' + 4 ≤ phiR R ∧ (cfgAR default (([10] ^ M) +> encRuns R)) [src_tm]⊢* cfgAR default (([10] ^ M') +> encRuns (2 :: rest')))
anchor_step_sound
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [src_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step src_tm cfg').isNone)
local_hub2_nil
    (B : zB) : (cfgAR (([10] ^ 6) +> B) (1 >> 1 >> default)) [src_tm]⊢⁺ cfgBL B (0 >> encBlocks [(6, 4)])
local_hub2_6_4
    (B : zB) : (cfgAR (([10] ^ 4) +> B) (1 >> 1 >> 0 >> encBlocks [(6, 4)])) [src_tm]⊢⁺ cfgBL B (0 >> encBlocks [(14, 0)])
multiStep_mapFlip
    (c : Cfg (Fin 2) (Fin 6)) (n : ℕ) : multiStep target_tm (mapFlipCfg c) n = (multiStep Anchor672.src_tm c n).map mapFlipCfg
reachesPlus_mapFlip
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : c₁ [Anchor672.src_tm]⊢⁺ c₂) : (mapFlipCfg c₁) [target_tm]⊢⁺ mapFlipCfg c₂
segmented_step_sound
    (s : Anchor672.SegState) (hv : Anchor672.ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', Anchor672.ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    ∀ s, Anchor672.ValidSeg s → ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', Anchor672.ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: One table, four starts. Exact macro law proved in Rocq. Real runs stay small, but the residues behave like Collatz digits, so a proof has to allow every sequence.
- Tracker: simulated to: 3.4e78 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^140,359,000 steps (native).
