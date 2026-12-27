# What others know about 1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart1.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA/SolutionPart1.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart0.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA/SolutionPart0.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart2.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA/SolutionPart2.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^8,924 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Machine: `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA` (`m_1rb1ra_1lc0rb_1ld0lb_1ra0le_hhh1lf_1lb0la`).
> Exports:
> - `tm`: transition table (bridged to `target_tm` in `has_segmented_reduction.lean`),
> - `SegMode = {.even, .odd}` (2 strictly nullary constructors), `SegState = SegMode × ℕ × List (Fin 2)`,
> - `ValidSeg`: `40 ≤ wallLen s ∧ tailWStar s.2.2 ≤ 20 * wallLen s` (run-weighted span
>   `tailWStar tail = tail.length + 8 * runs1 tail + (if runs1 tail = 0 then 8 else 0)`),
> - `segsL`: 2/3-region dominant-wall `[1, 1]^k` (+ `[1]` gadget for `.odd`) + `.wordRun`,
> - `segsR _ := []` (with right half-tape view `vR = .id [1, 1]`, `viewPrefixLen = 2 ≤ 8`),
> - Constructive bilateral `segsL_nowhere_dense` and `segsR_nowhere_dense` (zero `Classical.em`),
> - `cfgHubC0`, `evalCfg`, `evalCfg_eq_cfgHubC0`, `mkSegState`, `wallLen_mkSegState`,
>   `evalCfg_mkSegState`, `validSeg_mkSegState`, `segs_len_le_three`, `valid_seg_modes`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 7 longer or further statements are only in the file.

```text
init_star_step
    {c1 c2 c3 : Cfg (Fin 2) (Fin 6)} (hs : step tm c1 = some c2) (hrest : c2 [tm]⊢* c3) : c1 [tm]⊢* c3
init_plus_step_star
    {c1 c2 c3 : Cfg (Fin 2) (Fin 6)} (hs : step tm c1 = some c2) (hrest : c2 [tm]⊢* c3) : c1 [tm]⊢⁺ c3
init_sweep_A1
    ∀ (m : ℕ) (L R : zB), (mkInitCfg 0 1 L (([1] ^ m) +> R)) [tm]⊢* mkInitCfg 0 1 (([1] ^ m) +> L) R
init_sweep_B1
    ∀ (n : ℕ) (L R : zB), (mkInitCfg 1 1 L (([1] ^ n) +> R)) [tm]⊢* mkInitCfg 1 1 (([0] ^ n) +> L) R
init_reach_L_1111
    (L R : zB) : (mkInitCfg 2 0 (1 >> 1 >> 1 >> 1 >> L) R) [tm]⊢⁺ mkInitCfg 2 0 (1 >> 1 >> L) (1 >> 1 >> R)
init_sweepL_c0
    ∀ (n : ℕ) (L R : zB), (mkInitCfg 2 0 (([1] ^ (2 * n + 2)) +> L) R) [tm]⊢* mkInitCfg 2 0 (1 >> 1 >> L) (([1] ^ (2 * n)) +> R)
init_reach_C1_0
    (b : Fin 2) (L R : zB) : (mkInitCfg 2 1 (0 >> b >> L) R) [tm]⊢⁺ mkInitCfg 2 b L (1 >> 0 >> R)
init_reach_C1_1
    (L R : zB) : (mkInitCfg 2 1 (1 >> L) R) [tm]⊢⁺ mkInitCfg 2 0 L (1 >> R)
init_reach_L_1100
    (b : Fin 2) (L R : zB) : (mkInitCfg 2 0 (1 >> 1 >> 0 >> 0 >> b >> L) R) [tm]⊢⁺ mkInitCfg 2 b L (1 >> 1 >> 1 >> 0 >> 1 >> R)
init_reach_L_1101
    (L R : zB) : (mkInitCfg 2 0 (1 >> 1 >> 0 >> 1 >> L) R) [tm]⊢⁺ mkInitCfg 2 0 (0 >> 0 >> L) (1 >> 1 >> R)
init_reach_L_1110
    (L R : zB) : (mkInitCfg 2 0 (1 >> 1 >> 1 >> 0 >> L) R) [tm]⊢⁺ mkInitCfg 2 1 L (1 >> 1 >> 0 >> 1 >> R)
init_reach_R_sweep
    (m n : ℕ) (L R : zB) : (mkInitCfg 2 0 (0 >> L) (([1] ^ m) +> (0 >> (([1] ^ n) +> (0 >> R))))) [tm]⊢⁺ mkInitCfg 2 ((([0] ^ n) +> (([1] ^ (m + 3)) +> L)).head) ((([0] ^ n) +> (([1] ^ (m + 3)) +> L)).tail) (1 >> R)
init_drain_4_one
    (k : ℕ) (L : zB) : (mkInitCfg 2 0 (([1] ^ (2 * k + 5)) +> (([0] ^ 4) +> L)) ([11] +> default)) [tm]⊢⁺ mkInitCfg 2 0 (([1] ^ (2 * k + 11)) +> L) ([11] +> default)
init_drain_4
    ∀ (m k : ℕ) (L : zB), (mkInitCfg 2 0 (([1] ^ (2 * k + 5)) +> (([0] ^ (4 * m)) +> L)) ([11] +> default)) [tm]⊢* mkInitCfg 2 0 (([1] ^ (2 * (k + 3 * m) + 5)) +> L) ([11] +> default)
splitL_init_sound
    (l r : InitSide) : (mkInitCfg 2 0 (encInitSide l) (encInitSide r)) [tm]⊢* mkInitCfg 2 0 (encInitSide (splitInitL l r).1) (encInitSide (splitInitL l r).2)
init_to_start
    (init []) [tm]⊢⁺ encInitRaw (true, .nil, .cons .b1 0 .nil)
init_reaches_segmented_system_tm
    (init []) [tm]⊢⁺ evalCfg s₀
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
stepInitCHub_sound
    {h : Bool} {l r : InitSide} {s' : InitRaw} (hs : stepInitCHub h l r = some s') : (encInitRaw (h, l, r)) [tm]⊢⁺ encInitRaw s'
stepInit_sound
    {s s' : InitRaw} (hs : stepInit s = some s') : (encInitRaw s) [tm]⊢⁺ encInitRaw s'
stepInitN_sound
    ∀ (n : ℕ) (s s' : InitRaw), stepInitN n s = some s' → (encInitRaw s) [tm]⊢* encInitRaw s'
wb_base_B_nil
    (hR : Fin 2) (R : zB) : (enterCfg 1 [] (hR >> R)) [tm]⊢⁺ mkCfgB 0 hR ([111] +> default) R
wb_base_C_nil
    (hR : Fin 2) (R : zB) : (enterCfg 2 [] (hR >> R)) [tm]⊢⁺ mkCfgB 0 hR ([11] +> default) R
wb_base_D_nil
    (hR : Fin 2) (R : zB) : (enterCfg 3 [] (hR >> R)) [tm]⊢⁺ mkCfgB 0 hR ([1] +> default) R
wb_base_C_1
    (hR : Fin 2) (R : zB) : (enterCfg 2 [1] (hR >> R)) [tm]⊢⁺ mkCfgB 1 hR ([1111] +> default) R
wb_base_D_11
    (hR : Fin 2) (R : zB) : (enterCfg 3 [11] (hR >> R)) [tm]⊢⁺ mkCfgB 1 hR ([111111] +> default) R
wb_base_D_111
    (hR : Fin 2) (R : zB) : (enterCfg 3 [111] (hR >> R)) [tm]⊢⁺ mkCfgB 0 hR ([1111111] +> default) R
wb_pref_C11
    (xs : List (Fin 2)) (hR : Fin 2) (R : zB) : (enterCfg 2 (1 :: 1 :: xs) (hR >> R)) [tm]⊢⁺ enterCfg 3 xs (1 >> (1 >> (hR >> R)))
wb_pref_D110
    (xs : List (Fin 2)) (hR : Fin 2) (R : zB) : (enterCfg 3 (1 :: 1 :: 0 :: xs) (hR >> R)) [tm]⊢⁺ enterCfg 1 xs (1 >> (1 >> (0 >> (hR >> R))))
wb_pref_D1110
    (xs : List (Fin 2)) (hR : Fin 2) (R : zB) : (enterCfg 3 (1 :: 1 :: 1 :: 0 :: xs) (hR >> R)) [tm]⊢⁺ enterCfg 1 xs (0 >> (1 >> (1 >> (0 >> (hR >> R)))))
wb_pref_D1111
    (xs : List (Fin 2)) (hR : Fin 2) (R : zB) : (enterCfg 3 (1 :: 1 :: 1 :: 1 :: xs) (hR >> R)) [tm]⊢⁺ enterCfg 3 (1 :: 1 :: xs) (1 >> 1 >> (hR >> R))
wb_ret_11_A
    (L : List (Fin 2)) (hR : Fin 2) (R : zB) : (mkCfgB 0 1 (L +> default) (1 >> (hR >> R))) [tm]⊢⁺ mkCfgB 0 hR ((1 :: 1 :: L) +> default) R
wb_ret_11_B
    (L : List (Fin 2)) (hR : Fin 2) (R : zB) : (mkCfgB 1 1 (L +> default) (1 >> (hR >> R))) [tm]⊢⁺ mkCfgB 1 hR ((0 :: 0 :: L) +> default) R
wb_ret_110_A
    (L : List (Fin 2)) (hR : Fin 2) (R : zB) : (mkCfgB 0 1 (L +> default) (1 >> (0 >> (hR >> R)))) [tm]⊢⁺ mkCfgB 1 hR ((1 :: 1 :: 1 :: L) +> default) R
wb_ret_110_B
    (L : List (Fin 2)) (hR : Fin 2) (R : zB) : (mkCfgB 1 1 (L +> default) (1 >> (0 >> (hR >> R)))) [tm]⊢⁺ mkCfgB 0 hR ((1 :: 1 :: 1 :: L) +> default) R
wb_ret_0110_A
    (L : List (Fin 2)) (hR : Fin 2) (R : zB) : (mkCfgB 0 0 (L +> default) (1 >> (1 >> (0 >> (hR >> R))))) [tm]⊢⁺ mkCfgB 0 hR ((1 :: 1 :: 1 :: 1 :: L) +> default) R
wb_ret_0110_B
    (L : List (Fin 2)) (hR : Fin 2) (R : zB) : (mkCfgB 1 0 (L +> default) (1 >> (1 >> (0 >> (hR >> R))))) [tm]⊢⁺ enterCfg 2 L (1 >> (1 >> (1 >> (0 >> (hR >> R)))))
wb_ret_1110_A
    (L : List (Fin 2)) (hR : Fin 2) (R : zB) : (mkCfgB 0 1 (L +> default) (1 >> (1 >> (0 >> (hR >> R))))) [tm]⊢⁺ mkCfgB 1 hR ((1 :: 1 :: 1 :: 1 :: L) +> default) R
wb_ret_1110_B
    (L : List (Fin 2)) (hR : Fin 2) (R : zB) : (mkCfgB 1 1 (L +> default) (1 >> (1 >> (0 >> (hR >> R))))) [tm]⊢⁺ mkCfgB 0 hR ((1 :: 1 :: 1 :: 0 :: L) +> default) R
reflect_B_one
    (xs : List (Fin 2)) (hR : Fin 2) (R : zB) : ∃ cfg', ((enterCfg 1 (1 :: xs) (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut (1 :: xs) hR R cfg'
reflect_D_zero
    (xs : List (Fin 2)) (hR : Fin 2) (R : zB) : ∃ cfg', ((enterCfg 3 (0 :: xs) (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut (0 :: xs) hR R cfg'
reflect_C_11_lift
    (ys : List (Fin 2)) (hR : Fin 2) (R : zB) (hD : ∃ cfg', ((enterCfg 3 ys (1 >> (1 >> (hR >> R)))) [tm]⊢⁺ cfg') ∧ ReflectOut ys 1 (1 >> (hR >> R)) cfg') : ∃ cfg', ((enterCfg 2 (1 :: 1 :: ys) (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut (1 :: 1 :: ys) hR R cfg'
reflect_D_1111_lift
    (ws : List (Fin 2)) (hR : Fin 2) (R : zB) (hD : ∃ cfg', ((enterCfg 3 (1 :: 1 :: ws) (1 >> (1 >> (hR >> R)))) [tm]⊢⁺ cfg') ∧ ReflectOut (1 :: 1 :: ws) 1 (1 >> (hR >> R)) cfg') : ∃ cfg', ((enterCfg 3 (1 :: 1 :: 1 :: 1 :: ws) (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut (1 :: 1 :: 1 :: 1 :: ws) hR R cfg'
reflect_D_ones_lift
    (base : List (Fin 2)) (hD0 : ∀ hR R, ∃ cfg', ((enterCfg 3 base (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut base hR R cfg') (hD1 : ∀ hR R, ∃ cfg', ((enterCfg 3 (1 :: base) (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut (1 :: base) hR R cfg') (hD2 : ∀ hR R, ∃ cfg', ((enterCfg 3 (1 :: 1 :: base) (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut (1 :: 1 :: base) hR R cfg') (hD3 : ∀ hR R, ∃ cfg', ((enterCfg 3 (1 :: 1 :: 1 :: base) (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut (1 :: 1 :: 1 :: base) hR R cfg') : ∀ (k : ℕ) (hR : Fin 2) (R : zB), ∃ cfg', ((enterCfg 3 (([1] ^ k) ++ base) (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut (([1] ^ k) ++ base) hR R cfg'
reflect_list_step
    (r : ℕ) (ih_r : ∀ (L0 : List (Fin 2)) (q0 : Fin 6), (q0 = 1 ∨ q0 = 2 ∨ q0 = 3) → ∀ (hR0 : Fin 2) (R0 : zB), runs1 L0 < r → ∃ cfg', ((enterCfg q0 L0 (hR0 >> R0)) [tm]⊢⁺ cfg') ∧ ReflectOut L0 hR0 R0 cfg') (L : List (Fin 2)) : ∀ (k : ℕ) (q : Fin 6), (q = 1 ∨ q = 2 ∨ q = 3) → ∀ (hR : Fin 2) (R : zB), runs1 (([1] ^ k) ++ L) ≤ r → ∃ cfg', ((enterCfg q (([1] ^ k) ++ L) (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut (([1] ^ k) ++ L) hR R cfg'
reflect_sound
    ∀ (r : ℕ) (q : Fin 6), (q = 1 ∨ q = 2 ∨ q = 3) → ∀ (L : List (Fin 2)) (hR : Fin 2) (R : zB), runs1 L ≤ r → ∃ cfg', ((enterCfg q L (hR >> R)) [tm]⊢⁺ cfg') ∧ ReflectOut L hR R cfg'
reflect_D_two_ones
    (xs : List (Fin 2)) (hR : Fin 2) (R : zB) : ∃ cfg', ((enterCfg 3 (1 :: 1 :: xs) (hR >> R)) [tm]⊢⁺ cfg') ∧ ((step tm cfg').isNone ∨ (∃ L_rest, tailWStar L_rest ≤ tailWStar (1 :: 1 :: xs) + 8 ∧ cfg' = mkCfgB 0 hR ((1 :: 1 :: 1 :: L_rest) +> default) R) ∨ (∃ L', tailWStar L' ≤ tailWStar (1 :: 1 :: xs) + 4 ∧ cfg' = mkCfgB 1 hR (L' +> default) R))
wb_wall_shift_step
    (L R : zB) : (mkCfgB 2 0 (1 >> 1 >> 1 >> 1 >> L) R) [tm]⊢⁺ mkCfgB 2 0 (1 >> 1 >> L) (1 >> 1 >> R)
wb_wall_shift
    ∀ (k : ℕ) (L R : zB), (mkCfgB 2 0 (([1] ^ (2 * k + 2)) +> L) R) [tm]⊢* mkCfgB 2 0 (1 >> 1 >> L) (([1] ^ (2 * k)) +> R)
wb_sweep_A_ones
    ∀ (n : ℕ) (L R : zB), (mkCfgB 0 1 L (([1] ^ n) +> R)) [tm]⊢* mkCfgB 0 1 (([1] ^ n) +> L) R
wb_sweep_B_ones
    ∀ (n : ℕ) (L R : zB), (mkCfgB 1 1 L (([1] ^ n) +> R)) [tm]⊢* mkCfgB 1 1 (([0] ^ n) +> L) R
wb_bounce_A_end
    (L : zB) : (mkCfgB 0 1 L default) [tm]⊢⁺ cfgHubC0 L
wb_bounce_B_end
    (L : zB) : (mkCfgB 1 1 L (1 >> default)) [tm]⊢⁺ cfgHubC0 (1 >> 1 >> L)
wb_exit_A_wall
    (n : ℕ) (L : zB) : (mkCfgB 0 1 L (([1] ^ n) +> default)) [tm]⊢⁺ cfgHubC0 (([1] ^ n) +> L)
wb_exit_B_wall
    (n : ℕ) (L : zB) : (mkCfgB 1 1 L (([1] ^ (n + 1)) +> default)) [tm]⊢⁺ cfgHubC0 (1 >> 1 >> (([0] ^ n) +> L))
wb_drain4_core_D
    (L : zB) (hR : Fin 2) (R : zB) : (mkCfgB 3 1 (1 >> 1 >> 0 >> 0 >> 0 >> 0 >> L) (hR >> R)) [tm]⊢⁺ mkCfgB 0 hR (([1] ^ 7) +> L) R
wb_drain4_step
    (k : ℕ) (L : zB) : (cfgHubC0 (([1] ^ (2 * k + 3)) +> (([0] ^ 4) +> L))) [tm]⊢⁺ cfgHubC0 (([1] ^ (2 * (k + 3) + 3)) +> L)
wb_drain4_loop
    ∀ (q k : ℕ) (L : zB), (cfgHubC0 (([1] ^ (2 * k + 3)) +> (([0] ^ (4 * q)) +> L))) [tm]⊢* cfgHubC0 (([1] ^ (2 * (k + 3 * q) + 3)) +> L)
wb_boot_hop1
    (L : zB) : (cfgHubC0 (1 >> 1 >> 0 >> 0 >> 0 >> 0 >> L)) [tm]⊢⁺ cfgHubC0 (1 >> 1 >> 0 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> L)
wb_boot_hop2
    (L : zB) : (cfgHubC0 (1 >> 1 >> 0 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> L)) [tm]⊢⁺ cfgHubC0 (1 >> 1 >> 1 >> 1 >> 1 >> 0 >> 1 >> 1 >> 1 >> 1 >> 1 >> L)
```

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m83](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m83) (6 files name this machine)

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 2.2e79 steps

## Used here

- DeepMind's map ran here for 31,457,279 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^163,946 steps (trusted).
