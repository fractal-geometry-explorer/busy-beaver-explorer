# What others know about 1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_HHH0RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_HHH0RB.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^2,409 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
raw_BR_nil
    (X : zB) : ((1 >> X) {{1}}> default) [target_tm]⊢⁺ ((1 >> 1 >> X) <{{0}} default)
raw_BR_zero_halts
    (X Y : zB) : ∃ cfg_h, ((X {{1}}> (1 >> 0 >> 0 >> Y)) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
raw_BR_one
    (X Y : zB) : (X {{1}}> (1 >> 1 >> 0 >> 0 >> Y)) [target_tm]⊢⁺ ((1 >> 1 >> 1 >> 0 >> X) <{{0}} Y)
raw_BR_two_even
    (X Y : zB) : (X {{1}}> (1 >> 1 >> 1 >> 0 >> Y)) [target_tm]⊢⁺ ((1 >> 1 >> 0 >> 1 >> X) {{1}}> Y)
raw_BR_step_one
    (X Z : zB) : (X {{1}}> (1 >> 1 >> 1 >> Z)) [target_tm]⊢⁺ ((1 >> X) {{1}}> (1 >> 1 >> Z))
step_BR_ge3_one
    (d b : ℕ) (L R' : List (ℕ × ℕ)) : (evalSegCfg .BR L ((d + 3, b) :: R')) [target_tm]⊢⁺ evalSegCfg .BR (bumpHeadL L) ((d + 2, b) :: R')
br_drain_ge3
    (d b : ℕ) (L R' : List (ℕ × ℕ)) : (evalSegCfg .BR L ((d + 3, b) :: R')) [target_tm]⊢⁺ evalSegCfg .BR (bumpHeadLN d L) ((2, b) :: R')
raw_D0_nil_halts
    (X : zB) : ∃ cfg_h, ((⟨some 2, ⟨0, X, default⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
raw_D0_zero_zero_halts
    (X Y : zB) : ∃ cfg_h, ((⟨some 2, ⟨0, X, 1 >> 0 >> 0 >> 1 >> 0 >> 0 >> Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
raw_D0_zero_one
    (X Y : zB) : (⟨some 2, ⟨0, X, 1 >> 0 >> 0 >> 1 >> 1 >> 0 >> 0 >> Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some 2, ⟨0, 1 >> 0 >> 0 >> 0 >> X, 1 >> 1 >> 1 >> Y⟩⟩
raw_D0_zero_two_even
    (X Y : zB) : (⟨some 2, ⟨0, X, 1 >> 0 >> 0 >> 1 >> 1 >> 1 >> 0 >> Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ((1 >> 1 >> 0 >> 1 >> 0 >> 0 >> 0 >> 0 >> X) {{1}}> Y)
raw_D0_zero_ge3
    (X Z : zB) : (⟨some 2, ⟨0, X, 1 >> 0 >> 0 >> 1 >> 1 >> 1 >> Z⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ((1 >> 0 >> 0 >> 0 >> 0 >> X) {{1}}> (1 >> 1 >> Z))
raw_D0_one_halts
    (X Y : zB) : ∃ cfg_h, ((⟨some 2, ⟨0, X, 1 >> 1 >> 0 >> 0 >> Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ cfg_h) ∧ (step target_tm cfg_h).isNone
raw_D0_two_even
    (X Y : zB) : (⟨some 2, ⟨0, X, 1 >> 1 >> 1 >> 0 >> Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ((1 >> 1 >> 0 >> 0 >> 0 >> X) {{1}}> Y)
raw_D0_two_odd
    (X Y : zB) : (⟨some 2, ⟨0, X, 1 >> 1 >> 1 >> 0 >> 0 >> Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ((1 >> 1 >> 1 >> 0 >> 0 >> 0 >> X) <{{0}} Y)
raw_D0_three_even
    (X Y : zB) : (⟨some 2, ⟨0, X, 1 >> 1 >> 1 >> 1 >> 0 >> Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ((1 >> 1 >> 0 >> 1 >> 0 >> 0 >> X) {{1}}> Y)
raw_D0_ge3
    (X Z : zB) : (⟨some 2, ⟨0, X, 1 >> 1 >> 1 >> 1 >> Z⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ((1 >> 0 >> 0 >> X) {{1}}> (1 >> 1 >> Z))
raw_CL_zero
    (X Y : zB) : ((1 >> 0 >> X) <{{3}} Y) [target_tm]⊢⁺ ((1 >> X) {{1}}> (1 >> Y))
raw_CL_succ
    (X Y : zB) : ((1 >> X) <{{3}} Y) [target_tm]⊢⁺ (X <{{0}} (1 >> Y))
raw_AL_zero_0
    (X Y : zB) : ((1 >> 0 >> X) <{{0}} Y) [target_tm]⊢⁺ ⟨some 3, ⟨0, X, 1 >> Y⟩⟩
raw_AL_zero_pos
    (X Y : zB) : ((1 >> 0 >> 0 >> X) <{{0}} Y) [target_tm]⊢⁺ ⟨some 2, ⟨0, 1 >> X, 1 >> Y⟩⟩
raw_AL_succ
    (X Y : zB) : ((1 >> X) <{{0}} Y) [target_tm]⊢⁺ (X <{{3}} (1 >> Y))
raw_C0_nil
    (Y : zB) : (⟨some 3, ⟨0, default, Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some 2, ⟨0, 1 >> 0 >> 0 >> default, Y⟩⟩
raw_C0_zero_pos
    (Z Y : zB) : (⟨some 3, ⟨0, 1 >> 0 >> 0 >> Z, Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ((1 >> 1 >> 0 >> 1 >> Z) {{1}}> Y)
raw_C0_zero_0_0
    (X Y : zB) : (⟨some 3, ⟨0, 1 >> 0 >> 1 >> 0 >> X, Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some 3, ⟨0, X, 1 >> 1 >> 1 >> 0 >> Y⟩⟩
raw_C0_zero_0_pos
    (Z Y : zB) : (⟨some 3, ⟨0, 1 >> 0 >> 1 >> 0 >> 0 >> Z, Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some 2, ⟨0, 1 >> Z, 1 >> 1 >> 1 >> 0 >> Y⟩⟩
raw_C0_zero_0_succ
    (X Y : zB) : (⟨some 3, ⟨0, 1 >> 0 >> 1 >> X, Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ (X <{{3}} (1 >> 1 >> 1 >> 0 >> Y))
raw_C0_one_0
    (X Y : zB) : (⟨some 3, ⟨0, 1 >> 1 >> 0 >> X, Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some 3, ⟨0, X, 1 >> 0 >> 0 >> Y⟩⟩
raw_C0_one_pos
    (Z Y : zB) : (⟨some 3, ⟨0, 1 >> 1 >> 0 >> 0 >> Z, Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ ⟨some 2, ⟨0, 1 >> Z, 1 >> 0 >> 0 >> Y⟩⟩
raw_C0_ge2
    (X Y : zB) : (⟨some 3, ⟨0, 1 >> 1 >> X, Y⟩⟩ : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ (X <{{3}} (1 >> 0 >> 0 >> Y))
stepMacro_sound
    ∀ s : SegState, ValidSeg s → match stepMacro s.1 s.2.1 s.2.2 with | some s' => (evalCfg s) [target_tm]⊢⁺ evalCfg s' | none => ∃ c, ((evalCfg s) [target_tm]⊢⁺ c) ∧ (step target_tm c).isNone
step_BR_list_ind
    (L R : List (ℕ × ℕ)) (hs : ValidSeg (.BR, L, R)) : ∃ cfg', ((evalCfg (.BR, L, R)) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_step_sound
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
stepMacro_closed
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hs : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `C> 0 0` | 1 | 1 of 1 cells wrong, 23,619 times | `raw_D0_nil_halts` |
| `B> 1 0 0` | 2 | 1 of 2 cells wrong, 30,889 times; always the cell 1 to the right | `raw_BR_zero_halts` |
| `C> 0 1 1 0 0` | 4 | 1 of 4 cells wrong, 38 times; always the cell 3 to the right | `raw_D0_one_halts` |
| `C> 0 1 0 0 1 0 0` | 10 | 2 of 6 cells wrong, 41 times | `raw_D0_zero_zero_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "The fold map reaches a halt": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: A 3/2 map (a,b) to (a-2,b+3) with a complete event model, not in Rocq. The open question is whether every state returns.
- Tracker: simulated to: 1.3e80 steps

## Used here

- DeepMind's step map ran here for 4,225,695,744 macro steps (300 seconds, 7 December), no halt (`holdouts/dm_stepmaps_deep.json`).
- DeepMind's map ran here for 60,817,407 macro steps (5 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10,000,000 steps (native).
