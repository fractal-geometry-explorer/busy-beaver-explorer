# What others know about 1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RBHHH_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart1.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RBHHH_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/SolutionPart1.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart0.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RBHHH_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/SolutionPart0.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart2.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RBHHH_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/SolutionPart2.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^17.6 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Self-contained kernel-verified proof on `step290` (`SolutionPart0`) establishing:
> 1. **Exact 1-Step Global Bigram Density Invariant `D`**:
>    `D s = 4 * (ones s.l + ones s.r) - 3 * (pairs11 s.l + pairs11 s.r) - (s.l.length + s.r.length)
>           + bonusD s.mode s.hd (tag3 s.l) (tag3 s.r)`
>    with `bonusD ∈ [0, 7]`. Unconditionally non-decreasing (`D s' ≥ D s`) on EVERY atomic
>    `step290` step (both interior and boundary), and implies `bs.length ≤ 4 * ones bs + 7`
>    at both extremities (`l = []` and `r = []`) whenever `D s ≥ 0`.
> 2. **Exact 2-Layer Strict Interior Lyapunov `(Φ₁, Ψ)`**:
>    - Layer 1: `Phi1 s = ones s.l + ones s.r + c1 s.mode s.hd` (`≤ |l| + |r| + 2`), strictly
>      increasing on 3/14 interior rules and conserved on 11/14.
>    - Layer 2: `Psi s = 2 * moment s + bonusM s.mode s.hd`, strictly decreasing (`ΔΨ ≤ -1`)
>      on ALL 11/11 zero-delta interior rules.
> 3. **Universal Positive-Step Closure (`step_to_canon_290`)**:
>    Every `D s ≥ 0` canonical state (`L_A0`, `L_C0`, `R_C0`) reaches in `≥ 1` raw TM steps
>    either another `D s' ≥ 0` canonical state or a halting configuration, using `sweep_C0_zeros`
>    (`List.rec` on `List Bool`) live inside the interior loop.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
interior_reaches_exit_or_halt
    (s : State290) : ∃ cfg' : Cfg (Fin 2) (Fin 6), ReachesStar tm290 (enc290 s) cfg' ∧ ((∃ t' : State290, D t' ≥ D s ∧ IsExit290 t' ∧ cfg' = enc290 t') ∨ (step tm290 cfg').isNone)
turnaround_exit
    (s : State290) (hex : IsExit290 s) : ∃ s' : State290, ReachesStar tm290 (enc290 s) (enc290 s') ∧ D s' ≥ D s ∧ IsCanon290 s'
step_to_canon_290
    (s : State290) (hcan : IsCanon290 s) (hD : D s ≥ 0) : ∃ cfg' : Cfg (Fin 2) (Fin 6), ((enc290 s) [tm290]⊢⁺ cfg') ∧ ((∃ s' : State290, D s' ≥ 0 ∧ IsCanon290 s' ∧ cfg' = enc290 s') ∨ (step tm290 cfg').isNone)
step290_sound
    (s s' : State290) (dt : ℕ) (h : step290 s = some (s', dt)) : 0 < dt ∧ ReachesIn tm290 dt (enc290 s) (enc290 s')
step290_reachesPlus
    {s s' : State290} {dt : ℕ} (h : step290 s = some (s', dt)) : (enc290 s) [tm290]⊢⁺ enc290 s'
step290_halt
    (s : State290) (h : step290 s = none) : ∃ cfg' : Cfg (Fin 2) (Fin 6), ReachesStar tm290 (enc290 s) cfg' ∧ (step tm290 cfg').isNone
sweep_C0_zeros
    (zs l r : List Bool) (hz : ∀ b ∈ zs, b = false) : ReachesStar tm290 (enc290 ⟨.mC, false, zs ++ l, r⟩) (enc290 ⟨.mC, false, l, repTrue zs.length ++ r⟩)
reachesPlus_conj_of_tableIso
    {M_tgt M_src : Machine (Fin 2) (Fin 6)} {σ : Fin 6 → Fin 6} {f : Bool} (h_iso : ∀ (q : Fin 6) (a : Fin 2), M_tgt (σ q) a = (M_src q a).map (Counter.conjOut σ f)) {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : c₁ [M_src]⊢⁺ c₂) : (Counter.conjCfg σ f c₁) [M_tgt]⊢⁺ (Counter.conjCfg σ f c₂)
segmented_step_sound
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 1 1` | 1 | 1 of 1 cells wrong, 24,799,357 times | `step290_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Chaotic Ack-like Bell.
- Tracker: simulated to: 2.2e46 steps

## Used here

- DeepMind's map ran here for 1,275,068,415 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^18.1 steps (trusted).
