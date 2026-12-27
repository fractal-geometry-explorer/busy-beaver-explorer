# What others know about 1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RBHHH_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^81,275 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> E1 mirror-conjugation transport of BB(6) holdout `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---`
> (`1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---`, cl/1032552111, E1 group 108)
> to `1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD`.
>
> Exact table isomorphism (`mirror = true`, `Dir.left ↔ Dir.right`):
> `perm672` (`1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---` → `1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD`): `A↦C (0↦2), B↦D (1↦3), C↦F (2↦5), D↦B (3↦1), E↦E (4↦4), F↦A (5↦0)`.
> The blank-tape start state `A (0)` of `target_tm` corresponds to state `F (5)` of `anchor_tm`.
> Under reflection, `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---`'s 3-region right half-tape becomes `1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD`'s 3-region left half-tape
> (`segsL`), and `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---`'s blank left half-tape becomes `1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD`'s blank right half-tape (`segsR`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 3 longer or further statements are only in the file.

```text
anchor_init_reaches
    (⟨some 5, ⟨0, default, default⟩⟩ : Cfg (Fin 2) (Fin 6)) [anchor_tm]⊢⁺ anchor_evalCfg s₀
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
st_ar_0
    (l r : zB) : (cfgAR l (0 >> r)) [anchor_tm]⊢⁺ cfgBL (1 >> 0 >> l) r
st_ar_1
    (l r : zB) : (cfgAR l (1 >> 0 >> r)) [anchor_tm]⊢⁺ cfgAR (1 >> 0 >> l) r
st_ar_2
    (l r : zB) : (cfgAR l (1 >> 1 >> 0 >> r)) [anchor_tm]⊢⁺ cfgBL (0 >> 1 >> 0 >> l) (0 >> r)
st_ar_3
    (l r : zB) : (cfgAR l (1 >> 1 >> 1 >> r)) [anchor_tm]⊢⁺ cfgFL (1 >> 0 >> l) r
st_bl_10
    (l r : zB) : (cfgBL (1 >> 0 >> l) r) [anchor_tm]⊢⁺ cfgBL l (1 >> 1 >> r)
st_bl_cl
    (l r : zB) : (cfgBL l r) [anchor_tm]⊢⁺ cfgCL l (1 >> r)
st_cl_0
    (l r : zB) : (cfgCL (0 >> l) r) [anchor_tm]⊢⁺ cfgDL l (0 >> r)
st_cl_2_1
    (l r : zB) : (cfgCL (1 >> 1 >> l) (1 >> r)) [anchor_tm]⊢⁺ cfgFL l r
st_fl_10
    (l r : zB) : (cfgFL (1 >> 0 >> l) r) [anchor_tm]⊢⁺ cfgFL l (1 >> 0 >> r)
st_fl_dl
    (l r : zB) : (cfgFL l r) [anchor_tm]⊢⁺ cfgDL (0 >> l) (1 >> 0 >> r)
st_dl_3_halt
    (l r : zB) : (cfgDL (1 >> 1 >> 1 >> l) r) [anchor_tm]⊢⁺ cfgHalt l (0 >> 1 >> r)
st_dl_2_0
    (l r : zB) : (cfgDL (1 >> 1 >> 0 >> 0 >> l) r) [anchor_tm]⊢⁺ cfgFL l (1 >> r)
st_dl_2_1
    (l r : zB) : (cfgDL (1 >> 1 >> 0 >> 1 >> l) r) [anchor_tm]⊢⁺ cfgDL (1 >> l) (1 >> 0 >> 1 >> r)
st_dl_1_0
    (l r : zB) : (cfgDL (1 >> 0 >> 0 >> l) r) [anchor_tm]⊢⁺ cfgBL l (0 >> 1 >> r)
st_dl_1_1
    (l r : zB) : (cfgDL (1 >> 0 >> 1 >> l) r) [anchor_tm]⊢⁺ cfgAR l (1 >> r)
st_dl_0_1
    (l r : zB) : (cfgDL (0 >> 1 >> l) r) [anchor_tm]⊢⁺ cfgDL l (1 >> 0 >> r)
st_dl_000
    (l r : zB) : (cfgDL (0 >> 0 >> 0 >> l) r) [anchor_tm]⊢⁺ cfgAR l (1 >> r)
st_dl_001_0
    (l r : zB) : (cfgDL (0 >> 0 >> 1 >> l) (0 >> r)) [anchor_tm]⊢⁺ cfgAR (1 >> 1 >> l) r
st_dl_001_1
    (l r : zB) : (cfgDL (0 >> 0 >> 1 >> l) (1 >> 0 >> r)) [anchor_tm]⊢⁺ cfgBL (0 >> 1 >> 1 >> l) (0 >> r)
st_bl_empty
    (r : zB) : (cfgBL default r) [anchor_tm]⊢⁺ cfgAR default (1 >> 0 >> 1 >> r)
st_fl_empty
    (r : zB) : (cfgFL default r) [anchor_tm]⊢⁺ cfgAR default (([10] ^ 4) +> r)
st_ar_2_empty
    (r : zB) : (cfgAR default (1 >> 1 >> 0 >> r)) [anchor_tm]⊢⁺ cfgAR default (([10] ^ 4) +> r)
sweep_ar_10
    (n : ℕ) (l r : zB) : (cfgAR l (([10] ^ n) +> r)) [anchor_tm]⊢* cfgAR (([10] ^ n) +> l) r
sweep_bl_10
    (n : ℕ) (l r : zB) : (cfgBL (([10] ^ n) +> l) r) [anchor_tm]⊢* cfgBL l (([1] ^ (2 * n)) +> r)
sweep_fl_10
    (n : ℕ) (l r : zB) : (cfgFL (([10] ^ n) +> l) r) [anchor_tm]⊢* cfgFL l (([10] ^ n) +> r)
sweep_dl0_10
    (n : ℕ) (l r : zB) : (cfgDL (0 >> (([10] ^ n) +> l)) r) [anchor_tm]⊢* cfgDL (0 >> l) (([10] ^ n) +> r)
hub_c3_step
    (a c : ℕ) (r : zB) : (cfgAR default (([10] ^ a) +> (([1] ^ (c + 3)) +> r))) [anchor_tm]⊢⁺ cfgAR default (([10] ^ (a + 5)) +> (([1] ^ c) +> r))
hub_c3_iter
    (q a rem : ℕ) (r : zB) : (cfgAR default (([10] ^ a) +> (([1] ^ (3 * q + rem)) +> r))) [anchor_tm]⊢* cfgAR default (([10] ^ (a + 5 * q)) +> (([1] ^ rem) +> r))
hub_c0_step
    (a : ℕ) (r : zB) : (cfgAR default (([10] ^ a) +> (0 >> r))) [anchor_tm]⊢⁺ cfgAR default (1 >> 0 >> (([1] ^ (2 * a + 3)) +> r))
hub_bl_exit
    (M : ℕ) (r : zB) : (cfgBL (([10] ^ M) +> default) r) [anchor_tm]⊢⁺ cfgAR default (1 >> 0 >> (([1] ^ (2 * M + 1)) +> r))
hub_fl_exit
    (M : ℕ) (r : zB) : (cfgFL (([10] ^ M) +> default) r) [anchor_tm]⊢⁺ cfgAR default (([10] ^ (M + 4)) +> r)
hub_dl0_exit
    (M : ℕ) (r : zB) : (cfgDL (0 >> (([10] ^ (M + 1)) +> default)) r) [anchor_tm]⊢⁺ cfgAR default (([10] ^ (M + 4)) +> r)
step_ar_1_2_enter
    (a : ℕ) (B r : zB) : (cfgAR B (([10] ^ (a + 1)) +> (1 >> 1 >> 0 >> r))) [anchor_tm]⊢⁺ cfgAR (0 >> (([10] ^ a) +> B)) (1 >> 0 >> 1 >> 0 >> r)
step_ar0B_case2
    (a c : ℕ) (B r : zB) : (cfgAR (0 >> B) (([10] ^ a) +> (([1] ^ (c + 3)) +> (0 >> r)))) [anchor_tm]⊢⁺ cfgDL (0 >> 0 >> B) (([10] ^ (a + 2)) +> (([1] ^ c) +> (0 >> r)))
step_ar0B_case3
    (B r : zB) : (cfgAR (0 >> B) (1 >> 1 >> 0 >> r)) [anchor_tm]⊢⁺ cfgBL B (0 >> 1 >> 0 >> 1 >> 0 >> r)
step_bl_1a0B
    (a : ℕ) (B r : zB) : (cfgBL (([10] ^ a) +> (0 >> B)) (0 >> r)) [anchor_tm]⊢⁺ cfgDL B (0 >> (([1] ^ (2 * a + 1)) +> (0 >> r)))
step_fl_1a0B
    (a : ℕ) (B r : zB) : (cfgFL (([10] ^ a) +> (0 >> B)) r) [anchor_tm]⊢⁺ cfgDL (0 >> 0 >> B) (1 >> 0 >> (([10] ^ a) +> r))
step_dl00_1_on_1a0B_0
    (B r : zB) : (cfgDL (0 >> 0 >> 0 >> B) (1 >> 0 >> r)) [anchor_tm]⊢⁺ cfgAR B (1 >> 1 >> 0 >> r)
step_dl00_1_on_1a0B_1
    (B r : zB) : (cfgDL (0 >> 0 >> 1 >> 0 >> 0 >> B) (1 >> 0 >> r)) [anchor_tm]⊢⁺ cfgFL B (1 >> 0 >> 1 >> 0 >> r)
step_dl00_1_on_1a0B_2
    (B r : zB) : (cfgDL (0 >> 0 >> 1 >> 0 >> 1 >> 0 >> 0 >> B) (1 >> 0 >> r)) [anchor_tm]⊢⁺ cfgBL B (0 >> 1 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> r)
step_dl00_1_on_13B
    (B r : zB) : (cfgDL (0 >> 0 >> (([10] ^ 3) +> B)) (1 >> 0 >> r)) [anchor_tm]⊢⁺ cfgBL B (0 >> (([10] ^ 4) +> r))
step_dl00_1_on_1aB_ge3
    (m : ℕ) (B r : zB) : (cfgDL (0 >> 0 >> (([10] ^ (m + 3)) +> B)) (1 >> 0 >> r)) [anchor_tm]⊢⁺ cfgBL (([10] ^ m) +> B) (0 >> (([10] ^ 4) +> r))
step_dl1_on_1m0B_1
    (B r : zB) : (cfgDL (1 >> 0 >> 1 >> 0 >> 0 >> B) (1 >> 0 >> r)) [anchor_tm]⊢⁺ cfgDL B (0 >> (([10] ^ 3) +> r))
step_dl1_on_1m0B_ge2
    (m : ℕ) (B r : zB) : (cfgDL (1 >> 0 >> (([10] ^ (m + 2)) +> (0 >> B))) (1 >> 0 >> r)) [anchor_tm]⊢⁺ cfgDL B (0 >> (([1] ^ (2 * m + 3)) +> (0 >> (([10] ^ 2) +> r))))
step_bl_1bkB
    (b m : ℕ) (B r : zB) : (cfgBL (([10] ^ b) +> (([1] ^ (m + 2)) +> (0 >> B))) (0 >> r)) [anchor_tm]⊢⁺ cfgFL (([1] ^ m) +> (0 >> B)) (([1] ^ (2 * b)) +> (0 >> r))
step_fl_on_mB
    (m : ℕ) (B r : zB) : match m with | 0 => (cfgFL (0 >> B) r) [anchor_tm]⊢⁺ cfgDL (0 >> 0 >> B) (1 >> 0 >> r) | 1 => (cfgFL (1 >> 0 >> B) r) [anchor_tm]⊢⁺ cfgFL B (1 >> 0 >> r) | 2 => (cfgFL (1 >> 1 >> 0 >> B) r) [anchor_tm]⊢⁺ cfgDL (1 >> 0 >> B) (1 >> 0 >> 1 >> 0 >> r) | 3 => (cfgFL (1 >> 1 >> 1 >> 0 >> B) r) [anchor_tm]⊢⁺ cfgDL (1 >> 1 >> 0 >> B) (1 >> 0 >> 1 >> 0 >> r) | m' + 4 => ∃ c', ((cfgFL (([1] ^ (m' + 4)) +> (0 >> B)) r) [anchor_tm]⊢⁺ c') ∧ (step anchor_tm c').isNone
drainMod1_reaches
    (tail : List (ℕ × ℕ)) : ∀ a : ℕ, ∃ (m : SegMode) (a' : ℕ) (tail' : List (ℕ × ℕ)), (m = .hub0 ∨ m = .hub2) ∧ a ≤ a' ∧ blockSpan tail' ≤ blockSpan tail ∧ (cfgAR default (([10] ^ a) +> encBlocks tail)) [anchor_tm]⊢* anchor_evalCfg (m, a', tail')
drainFL_runs
    (R : List ℕ) : IsNorm R → ∀ M : ℕ, (∃ (M' : ℕ) (tail' : List ℕ), IsNorm tail' ∧ M ≤ M' ∧ spanR tail' ≤ spanR R ∧ (cfgAR default (([10] ^ M) +> encRuns R)) [anchor_tm]⊢* cfgAR default (([10] ^ M') +> (0 >> encRuns tail'))) ∨ (∃ (M' : ℕ) (rest' : List ℕ), IsNorm rest' ∧ M ≤ M' ∧ spanR rest' + 3 ≤ spanR R ∧ phiR rest' + 4 ≤ phiR R ∧ (cfgAR default (([10] ^ M) +> encRuns R)) [anchor_tm]⊢* cfgAR default (([10] ^ M') +> encRuns (2 :: rest')))
anchor_segmented_step_sound
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((anchor_evalCfg s) [anchor_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = anchor_evalCfg s') ∨ (step anchor_tm cfg').isNone)
multiStep_conj_eq
    (n : ℕ) (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm (mapFlipCfg c) n = (multiStep anchor_tm c n).map mapFlipCfg
reachesPlus_conj
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : c₁ [anchor_tm]⊢⁺ c₂) : (mapFlipCfg c₁) [target_tm]⊢⁺ (mapFlipCfg c₂)
warmup_238_247
    (L : zB) : (cfgAR ([10] ^ 6 +> L) (1 >> 1 >> default)) [anchor_tm]⊢⁺ cfgAR (0 >> ([10] ^ 5 +> L)) (1 >> 0 >> 1 >> default)
warmup_247_252
    (L : zB) : (cfgAR (0 >> ([10] ^ 5 +> L)) (1 >> 0 >> 1 >> default)) [anchor_tm]⊢⁺ cfgBL (([10] ^ 3) +> (0 >> ([10] ^ 5 +> L))) default
warmup_258_263
    (L : zB) : (cfgBL (0 >> ([10] ^ 5 +> L)) (([1] ^ 6) +> default)) [anchor_tm]⊢⁺ cfgAR (0 >> ([10] ^ 3 +> L)) (1 >> 0 >> (([1] ^ 7) +> default))
warmup_263_269
    (L : zB) : (cfgAR (0 >> ([10] ^ 3 +> L)) (1 >> 0 >> (([1] ^ 7) +> default))) [anchor_tm]⊢⁺ cfgFL (([10] ^ 2) +> (0 >> ([10] ^ 3 +> L))) (([1] ^ 4) +> default)
warmup_277_291
    (L : zB) : (cfgFL (0 >> ([10] ^ 3 +> L)) (([10] ^ 2) +> (([1] ^ 4) +> default))) [anchor_tm]⊢⁺ cfgAR (0 >> L) (1 >> 1 >> 0 >> (([10] ^ 4) +> (([1] ^ 4) +> default)))
warmup_291_299
    (L : zB) : (cfgAR (0 >> L) (1 >> 1 >> 0 >> (([10] ^ 4) +> (([1] ^ 4) +> default)))) [anchor_tm]⊢⁺ cfgBL L (0 >> (([10] ^ 6) +> (([1] ^ 4) +> default)))
segmented_step_sound
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: One table, four starts. Exact macro law proved in Rocq. Real runs stay small, but the residues behave like Collatz digits, so a proof has to allow every sequence.
- Tracker: simulated to: 2.5e79 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^140,359,000 steps (native).
