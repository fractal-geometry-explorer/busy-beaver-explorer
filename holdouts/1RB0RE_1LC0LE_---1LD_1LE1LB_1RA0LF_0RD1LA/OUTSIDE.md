# What others know about 1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RE_1LC0LE_HHH1LD_1LE1LB_1RA0LF_0RD1LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RE_1LC0LE_HHH1LD_1LE1LB_1RA0LF_0RD1LA.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^764.2 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
step_FPUMP_zero
    (zf0 a_u : ℕ) (Rs_u : List (ℕ × ℕ)) (Lt : List ℕ) : (fpumpCfg zf0 a_u Rs_u (0 :: Lt)) [target_tm]⊢⁺ fpumpCfg (zf0 + 2) a_u Rs_u Lt
step_FPUMP_nil
    (zf0 a_u : ℕ) (Rs_u : List (ℕ × ℕ)) : (fpumpCfg zf0 a_u Rs_u []) [target_tm]⊢⁺ evalCfg (.mAR, 1, (zf0, a_u) :: Rs_u, [0])
step_FPUMP_pos
    (zf0 a_u : ℕ) (Rs_u : List (ℕ × ℕ)) (d : ℕ) (Lt : List ℕ) : (fpumpCfg zf0 a_u Rs_u ((d + 1) :: Lt)) [target_tm]⊢⁺ evalCfg (.mAR, 1, (zf0 + 1, a_u) :: Rs_u, d :: Lt)
step_FPUMP_sweep
    (zs : List ℕ) (zf0 a_u : ℕ) (Rs_u : List (ℕ × ℕ)) (rem : List ℕ) (hzs : ∀ x ∈ zs, x = 0) (hrem : rem = [] ∨ ∃ d Lt, rem = (d + 1) :: Lt) : (fpumpCfg zf0 a_u Rs_u (zs ++ rem)) [target_tm]⊢⁺ evalCfg (.mAR, 1, ((fpumpOut zf0 zs.length rem).1, a_u) :: Rs_u, (fpumpOut zf0 zs.length rem).2)
step_DL_001_enter
    (r1 : ℕ) (Rs : List (ℕ × ℕ)) (Lt : List ℕ) : (evalCfg (.mDL, r1, Rs, 0 :: 0 :: 1 :: Lt)) [target_tm]⊢⁺ fpumpCfg 1 (r1 + 3) Rs Lt
step_DL_sound
    (r1 : ℕ) (Rs : List (ℕ × ℕ)) (L : List ℕ) (s' : SegState) (hv : ValidSeg (.mDL, r1, Rs, L)) (h : stepDL r1 Rs L = some s') : ValidSeg s' ∧ ((evalCfg (.mDL, r1, Rs, L)) [target_tm]⊢⁺ evalCfg s')
step_DL_halts
    (r1 : ℕ) (Rs : List (ℕ × ℕ)) (L : List ℕ) (_ : ValidSeg (.mDL, r1, Rs, L)) (h : stepDL r1 Rs L = none) : ∃ cfg', ((evalCfg (.mDL, r1, Rs, L)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_BL_2_enter
    (r6 : ℕ) (Rs : List (ℕ × ℕ)) (Lt : List ℕ) : (evalCfg (.mBL, r6 + 6, Rs, 2 :: Lt)) [target_tm]⊢⁺ fpumpCfg 0 (r6 + 5) Rs (0 :: Lt)
step_BL_sound
    (r1 : ℕ) (Rs : List (ℕ × ℕ)) (L : List ℕ) (s' : SegState) (hv : ValidSeg (.mBL, r1, Rs, L)) (h : stepBL r1 Rs L = some s') : ValidSeg s' ∧ ((evalCfg (.mBL, r1, Rs, L)) [target_tm]⊢⁺ evalCfg s')
step_BL_halts
    (r1 : ℕ) (Rs : List (ℕ × ℕ)) (L : List ℕ) (hv : ValidSeg (.mBL, r1, Rs, L)) (h : stepBL r1 Rs L = none) : ∃ cfg', ((evalCfg (.mBL, r1, Rs, L)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_AR_z1_enter
    (a_u : ℕ) (Rs2 : List (ℕ × ℕ)) (L : List ℕ) : (evalCfg (.mAR, 1, (1, a_u + 1) :: Rs2, L)) [target_tm]⊢⁺ fpumpCfg 0 a_u Rs2 (0 :: L)
step_AR_z_ge3
    (z a1 : ℕ) (Rs2 : List (ℕ × ℕ)) (L : List ℕ) : (evalCfg (.mAR, 1, (z + 3, a1) :: Rs2, L)) [target_tm]⊢⁺ evalCfg (.mDL, 2, (z, a1) :: Rs2, 0 :: L)
step_AR_sound
    (r1 : ℕ) (Rs : List (ℕ × ℕ)) (L : List ℕ) (s' : SegState) (hv : ValidSeg (.mAR, r1, Rs, L)) (h : stepAR r1 Rs L = some s') : ValidSeg s' ∧ ((evalCfg (.mAR, r1, Rs, L)) [target_tm]⊢⁺ evalCfg s')
step_AR_halts
    (r1 : ℕ) (Rs : List (ℕ × ℕ)) (L : List ℕ) (hv : ValidSeg (.mAR, r1, Rs, L)) (h : stepAR r1 Rs L = none) : ∃ cfg', ((evalCfg (.mAR, r1, Rs, L)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
segmented_step_sound
    (s s' : SegState) (hv : ValidSeg s) (h : stepMacro s = some s') : ValidSeg s' ∧ ((evalCfg s) [target_tm]⊢⁺ evalCfg s')
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: One table: the second is the mirror from another start. Law proved in Rocq for all stacks. The bottom of the tape closes if a thick block survives, and nothing yet proves that it does.
- Tracker: simulated to: 1.6e79 steps

## Used here

- DeepMind's step map ran here for 4,580,704,256 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- Deepest run in our ledger: 10^10.7 steps (trusted).
- DeepMind states a deeper reach (10^764.2).
