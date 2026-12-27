# What others know about 1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LB_0LC0RD_1LA1LB_0REHHH_0RF1RD_1RB1RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LB_0LC0RD_1LA1LB_0REHHH_0RF1RD_1RB1RE.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart0.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LB_0LC0RD_1LA1LB_0REHHH_0RF1RD_1RB1RE/SolutionPart0.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^10.1 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Self-contained `SolutionPart0` implementing:
> 1. Exact 3-mode hub transducer `stepAtomic` (`Mode192`, `HState192`) and TM soundness on `tm192`.
> 2. Direct `List.rec` multi-step sweep lemma (`sweep_B0_10_list`) over maximal `(true :: false)*`
>    prefixes (`splitTF`), replacing iterated `B0` scans inside `interior_terminates`.
> 3. 1-step `noDoubleOne r` and density invariant `D_ok` (`4 * pairs11 l + |l| + |r| ≤ 5 * phi1 + bonusD`).
> 4. Zero-bonus 2-layer lexicographic Lyapunov `(W + 2 - phi1, W * (W + 2) - M_mom)` paired with the
>    live `List.rec` sweep `sweep_B0_10_list`, proving every interior configuration reaches the halting
>    doorway (`D1`) or one of the 10 boundary exits, each collapsing in `1..3` atomic steps to
>    `mkML r := ⟨.mD, false, [false, true], r⟩` or `mkMR l := ⟨.mB, false, l, []⟩`.
> 5. Constructive bilateral `Or.inl` `IsNowhereDenseHalf` for `bitsToSegs`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
stepAtomic_sound
    (s s' : HState192) (dt : ℕ) (h : stepAtomic s = some (s', dt)) : 0 < dt ∧ multiStep tm192 (enc192 s) dt = some (enc192 s')
stepAtomic_reachesPlus
    {s s' : HState192} {dt : ℕ} (h : stepAtomic s = some (s', dt)) : (enc192 s) [tm192]⊢⁺ enc192 s'
sweep_B0_10_list
    (xs : List Bool) (l r : List Bool) : (enc192 ⟨.mB, false, repTF xs ++ l, r⟩) [tm192]⊢* enc192 ⟨.mB, false, l, repTF xs ++ r⟩
boundary_to_ext
    {s : HState192} (hnb : isInterior s = false) (hr : noDoubleOne s.r) (hd : D_ok s) : ∃ cfg', ((enc192 s) [tm192]⊢* cfg') ∧ ((∃ s', ValidExt s' ∧ cfg' = enc192 s') ∨ (step tm192 cfg').isNone = true)
interior_terminates
    (W : ℕ) : ∀ (k1 : ℕ), ∀ (k2 : ℕ), ∀ (s : HState192), s.l.length + s.r.length = W → W + 2 - phi1 s = k1 → W * (W + 2) - M_mom s = k2 → noDoubleOne s.r → D_ok s → ∃ cfg', ((enc192 s) [tm192]⊢* cfg') ∧ ((∃ s', ValidExt s' ∧ cfg' = enc192 s') ∨ (step tm192 cfg').isNone = true)
entry_192_to_start
    multiStep tm192 (init []) 1 = some (enc192 ⟨.mB, false, [true], []⟩)
entry_192
    (init []) [tm192]⊢⁺ enc192 s0_192
segmented_step_sound
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
extremity_closed_tm192
    (s : HState192) (hs : ValidExt s) : ∃ cfg', ((enc192 s) [tm192]⊢⁺ cfg') ∧ ((∃ s', ValidExt s' ∧ cfg' = enc192 s') ∨ (step tm192 cfg').isNone = true)
segmented_system_closed
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 3210](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L3210): proved to halt together with `1RB1RF_0LC0RE_1LD1LB_1RB0LB_0RF---_0RA1RE`

## Wiki and community tracker

- Tracker class: Chaotic Ack-like Bell.
- Tracker: simulated to: 1.4e36 steps

## Used here

- DeepMind's map ran here for 56,623,103 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^14.0 steps (trusted).
