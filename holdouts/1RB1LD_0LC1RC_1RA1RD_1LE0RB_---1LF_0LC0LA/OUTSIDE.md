# What others know about 1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LD_0LC1RC_1RA1RD_1LE0RB_HHH1LF_0LC0LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1LD_0LC1RC_1RA1RD_1LE0RB_HHH1LF_0LC0LA.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- [PriorGuarded.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1LD_0LC1RC_1RA1RD_1LE0RB_HHH1LF_0LC0LA/PriorGuarded.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^554.3 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Standalone, self-contained kernel-verified `HasOneSidedWordStackReduction target_tm` (`Option B`)
> for E1 Group 46 (`E1-92`), with ZERO dependency on `PriorGuarded` or `set_option`:
> - **4 nullary control modes (`StackMode`, `4 ≤ 6`):** `mCR` (`{{1}}>`), `mFL` (`<{{5}}`
>   on head bit `0`), `mF1` (`<{{5}}` with `modePfxL = [1]`), `mAL` (`<{{2}}` on empty `R`),
>   eliminating 3 raw TM control states (`0`, `3`, `4`; witness `q_elim = 4`).
> - **Right-side word-stack alphabet (`TokR`, `3 ≤ 5`, `NoFactor [0, 0, 1]`):**
>   `R1 = [1]`, `R10 = [1, 0]`, `R50 = [1, 1, 1, 1, 1, 0]` (designated `tR`). All `stride = 1, offset = 1`.
> - **Left-side word-stack alphabet (`TokL`, `3 ≤ 5`, dense binary):**
>   `L0 = [0]`, `L1 = [1]`, `L011 = [0, 1, 1]` (designated `tL`). All `stride = 1, offset = 1`.
> - **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47` on `.rightSide`):**
>   every structural invariant is purely local (`headOkL`/`headOkR`/`winOkL`/`winOkR`/`tailOkL`/`tailOkR`).
> - **Bilateral `PopsTop` multi-cell sweeps on the real blank-tape orbit:**
>   - `orbit_word_sweep_L` (`tL = .L011`, `d = 4 ≥ 3`): `k_orbL = 134` (`mFL → mF1`).
>   - `orbit_word_sweep_R` (`tR = .R50`, `d = 3 ≥ 3`): `k_orbR = 266` (`mCR → mCR`, `32*m`-step paired sweep).
> - **Exact halting exit-gate soundness (`step_none_halts`):** `n_h ∈ {3, 6} ≤ 64`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 5 longer or further statements are only in the file.

```text
init_reaches_start
    ReachesPlus target_tm (init []) (evalListCounterCfg startState)
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
multiStep_one_of_step
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : step target_tm c₁ = some c₂) : multiStep target_tm c₁ 1 = some c₂
mstep_0
    (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c
step_C_111
    (L R : tape) : multiStep target_tm (L {{1}}> (1 >> 1 >> 1 >> R)) 3 = some ((0 >> 1 >> 1 >> L) {{1}}> R)
sweep_C_111
    ∀ (q : ℕ) (L R : tape), multiStep target_tm (L {{1}}> (([111] ^ q) +> R)) (3 * q) = some ((([011] ^ q) +> L) {{1}}> R)
step_C_10_nil
    (L : tape) : multiStep target_tm (L {{1}}> (1 >> 0 >> default)) 3 = some ((1 >> 1 >> 1 >> L) {{1}}> default)
step_C_101
    (L R : tape) : multiStep target_tm (L {{1}}> (1 >> 0 >> 1 >> R)) 4 = some ((0 >> 1 >> L) {{1}}> (1 >> R))
step_C_110
    (L R : tape) : multiStep target_tm (L {{1}}> (1 >> 1 >> 0 >> R)) 4 = some ((1 >> L) <{{5}} (1 >> 1 >> R))
step_C_1110
    (L R : tape) : multiStep target_tm (L {{1}}> (1 >> 1 >> 1 >> 0 >> R)) 6 = some ((1 >> 1 >> 1 >> 1 >> L) {{1}}> R)
step_A_0
    (L : tape) : multiStep target_tm ((0 >> L) <{{2}} default) 2 = some ((1 >> 1 >> L) {{1}}> default)
step_A_1
    (L : tape) : multiStep target_tm ((1 >> L) <{{2}} default) 3 = some (L <{{5}} (1 >> 1 >> default))
step_F_00
    (L R : tape) : multiStep target_tm ((0 >> 0 >> L) <{{5}} R) 3 = some ((1 >> 1 >> L) {{1}}> R)
step_F_01
    (L R : tape) : multiStep target_tm ((0 >> 1 >> L) <{{5}} R) 4 = some (L <{{5}} (1 >> 1 >> R))
step_F_10
    (L R : tape) : multiStep target_tm ((1 >> 0 >> L) <{{5}} R) 6 = some (L <{{5}} (1 >> 1 >> R))
step_F_1101
    (L R : tape) : multiStep target_tm ((1 >> 1 >> 0 >> 1 >> L) <{{5}} R) 4 = some (L <{{5}} (1 >> 1 >> 1 >> 0 >> R))
step_F_111
    (L R : tape) : multiStep target_tm ((1 >> 1 >> 1 >> L) <{{5}} R) 3 = some ((0 >> L) {{1}}> (1 >> 0 >> R))
halt_F_1100
    (L R : tape) : ∃ cfg_h, multiStep target_tm ((1 >> 1 >> 0 >> 0 >> L) <{{5}} R) 3 = some cfg_h ∧ (step target_tm cfg_h).isNone
step_F_11_011011
    (L R : tape) : multiStep target_tm ((1 >> 1 >> 0 >> 1 >> 1 >> 0 >> 1 >> 1 >> L) <{{5}} R) 10 = some ((1 >> 1 >> L) <{{5}} (1 >> 1 >> 1 >> 1 >> 1 >> 0 >> R))
sweep_F_11_pairs
    ∀ (m : ℕ) (L R : tape), multiStep target_tm ((1 >> 1 >> (([011011] ^ m) +> L)) <{{5}} R) (10 * m) = some ((1 >> 1 >> L) <{{5}} (([111110] ^ m) +> R))
step_sound_mCR
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hv : validL L = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepMacro ⟨.mCR, L, R⟩ = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mCR, L, R⟩ s' k_step ∧ multiStep target_tm (evalListCounterCfg ⟨.mCR, L, R⟩) k_step = some (evalListCounterCfg s')
step_sound_mAL
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hvR : R.isEmpty = true) (hv : validL L = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepMacro ⟨.mAL, L, R⟩ = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mAL, L, R⟩ s' k_step ∧ multiStep target_tm (evalListCounterCfg ⟨.mAL, L, R⟩) k_step = some (evalListCounterCfg s')
step_sound_mFL
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hv : validL L = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepMacro ⟨.mFL, L, R⟩ = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mFL, L, R⟩ s' k_step ∧ multiStep target_tm (evalListCounterCfg ⟨.mFL, L, R⟩) k_step = some (evalListCounterCfg s')
guarded_list_counter_step_sound
    ∀ s s', sys.validState s = true → sys.stepMacro s = some s' → sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k_step ∧ multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s')
guarded_list_counter_halt_sound
    ∀ s, sys.validState s = true → sys.stepMacro s = none → ∃ k_halt cfg_h, k_halt ≤ 64 ∧ multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧ (step target_tm cfg_h).isNone
orbit_sw_multi
    multiStep target_tm (evalListCounterCfg orbitSt_106) 19 = some (evalListCounterCfg orbitSt_106_next)
orbit_sw_witness
    ∃ n_sw s_sw s_sw' k_sw, n_sw ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧ sys.stepMacro s_sw = some s_sw' ∧ 12 ≤ k_sw ∧ multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧ ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨ (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R))
parametric_sweep_family
    ∃ s_fam : ℕ → GLCState ListCounterMode TokL TokR, ∀ n : ℕ, sys.validState (s_fam n) = true ∧ ∃ s' k_fam, sys.stepMacro (s_fam n) = some s' ∧ n + 2 ≤ k_fam ∧ multiStep target_tm (evalListCounterCfg (s_fam n)) k_fam = some (evalListCounterCfg s') ∧ ((ConsumesTopCounter sys.specL (s_fam n).L s'.L ∧ n + 1 ≤ topRecordBitLen sys.specL (s_fam n).L) ∨ (ConsumesTopCounter sys.specR (s_fam n).R s'.R ∧ n + 1 ≤ topRecordBitLen sys.specR (s_fam n).R))
mstep_0
    (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c
step_C_111
    (L R : tape) : multiStep target_tm (L {{1}}> (1 >> 1 >> 1 >> R)) 3 = some ((0 >> 1 >> 1 >> L) {{1}}> R)
sweep_C_111
    (q : ℕ) (L R : tape) : multiStep target_tm (L {{1}}> (([111] ^ q) +> R)) (3 * q) = some ((([011] ^ q) +> L) {{1}}> R)
step_C_10_nil
    (L : tape) : multiStep target_tm (L {{1}}> (1 >> 0 >> default)) 3 = some ((1 >> 1 >> 1 >> L) {{1}}> default)
step_C_101
    (L R : tape) : multiStep target_tm (L {{1}}> (1 >> 0 >> 1 >> R)) 4 = some ((0 >> 1 >> L) {{1}}> (1 >> R))
sweep_C_10
    (k : ℕ) (L R : tape) : multiStep target_tm (L {{1}}> (([10] ^ k) +> (1 >> R))) (4 * k) = some ((([01] ^ k) +> L) {{1}}> (1 >> R))
step_C_110
    (L R : tape) : multiStep target_tm (L {{1}}> (1 >> 1 >> 0 >> R)) 4 = some ((1 >> L) <{{5}} (1 >> 1 >> R))
step_C_1110
    (L R : tape) : multiStep target_tm (L {{1}}> (1 >> 1 >> 1 >> 0 >> R)) 6 = some ((1 >> 1 >> 1 >> 1 >> L) {{1}}> R)
step_A_0
    (L : tape) : multiStep target_tm ((0 >> L) <{{2}} default) 2 = some ((1 >> 1 >> L) {{1}}> default)
step_A_1
    (L : tape) : multiStep target_tm ((1 >> L) <{{2}} default) 3 = some (L <{{5}} (1 >> 1 >> default))
step_F_00
    (L R : tape) : multiStep target_tm ((0 >> 0 >> L) <{{5}} R) 3 = some ((1 >> 1 >> L) {{1}}> R)
step_F_01
    (L R : tape) : multiStep target_tm ((0 >> 1 >> L) <{{5}} R) 4 = some (L <{{5}} (1 >> 1 >> R))
step_F_10
    (L R : tape) : multiStep target_tm ((1 >> 0 >> L) <{{5}} R) 6 = some (L <{{5}} (1 >> 1 >> R))
step_F_1101
    (L R : tape) : multiStep target_tm ((1 >> 1 >> 0 >> 1 >> L) <{{5}} R) 4 = some (L <{{5}} (1 >> 1 >> 1 >> 0 >> R))
step_F_111
    (L R : tape) : multiStep target_tm ((1 >> 1 >> 1 >> L) <{{5}} R) 3 = some ((0 >> L) {{1}}> (1 >> 0 >> R))
halt_F_1100
    (L R : tape) : ∃ cfg_h, multiStep target_tm ((1 >> 1 >> 0 >> 0 >> L) <{{5}} R) 3 = some cfg_h ∧ (step target_tm cfg_h).isNone = true
step_F_11_011011
    (L R : tape) : multiStep target_tm ((1 >> 1 >> 0 >> 1 >> 1 >> 0 >> 1 >> 1 >> L) <{{5}} R) 10 = some ((1 >> 1 >> L) <{{5}} (1 >> 1 >> 1 >> 1 >> 1 >> 0 >> R))
sweep_F_11_pairs
    (m : ℕ) (L R : tape) : multiStep target_tm ((1 >> 1 >> (([011011] ^ m) +> L)) <{{5}} R) (10 * m) = some ((1 >> 1 >> L) <{{5}} (([111110] ^ m) +> R))
step_C_R50_pair
    (L R : tape) : multiStep target_tm ((1 >> L) {{1}}> ([111110111110] +> R)) 32 = some (([1111011011010] +> L) {{1}}> R)
sweep_C_R50_pairs
    (k : ℕ) (L R : tape) : multiStep target_tm ((1 >> L) {{1}}> (([111110] ^ (2 * (k + 1))) +> R)) (32 * (k + 1)) = some (([1111] +> (([011011010111] ^ k) +> ([011011010] +> L))) {{1}}> R)
step_sound_mCR
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hL : validL L = true) (hR : validR R = true) (s' : GuardedStackState StackMode TokL TokR) (hs : stepCR L R = some s') : evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR true (modeIsRight s'.mode) 0 0 (gsEffCushionLen specL (modePfxL s'.mode) s'.L) 0 L s'.L R s'.R n ∧ (modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg ⟨.mCR, L, R⟩) n Dir.left) ∧ ((evalStackCfg ⟨.mCR, L, R⟩) [target_tm]⊢^{n} evalStackCfg s')
step_sound_mAL
    (L : List (TokL × ℕ)) (hL : validL L = true) (s' : GuardedStackState StackMode TokL TokR) (hs : stepAL L = some s') : evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR false (modeIsRight s'.mode) 0 0 (gsEffCushionLen specL (modePfxL s'.mode) s'.L) 0 L s'.L [] s'.R n ∧ (modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg ⟨.mAL, L, []⟩) n Dir.right) ∧ ((evalStackCfg ⟨.mAL, L, []⟩) [target_tm]⊢^{n} evalStackCfg s')
step_sound_mFL
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hL : validL L = true) (hR : validR R = true) (hhL : okHeadL .mFL L = true) (s' : GuardedStackState StackMode TokL TokR) (hs : stepFL L R = some s') : evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR false (modeIsRight s'.mode) 0 0 (gsEffCushionLen specL (modePfxL s'.mode) s'.L) 0 L s'.L R s'.R n ∧ (modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg ⟨.mFL, L, R⟩) n Dir.right) ∧ ((evalStackCfg ⟨.mFL, L, R⟩) [target_tm]⊢^{n} evalStackCfg s')
step_sound_mF1
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hL : validL L = true) (hR : validR R = true) (s' : GuardedStackState StackMode TokL TokR) (hs : stepF1 L R = some s') : evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR false (modeIsRight s'.mode) 1 0 (gsEffCushionLen specL (modePfxL s'.mode) s'.L) 0 L s'.L R s'.R n ∧ (modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg ⟨.mF1, L, R⟩) n Dir.right) ∧ ((evalStackCfg ⟨.mF1, L, R⟩) [target_tm]⊢^{n} evalStackCfg s')
one_sided_word_stack_step_sound
    ∀ s s', evalOneSidedValid guardSpec s = true → stepStack s = some s' → evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode) (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R) (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R) s.L s'.L s.R s'.R n ∧ (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧ (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧ ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')
one_sided_word_stack_halt_sound
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 1 F> 1` | 3 | 1 of 3 cells wrong, 11,997,930 times | `halt_F_1100`, `guarded_list_counter_halt_sound` |
| `0 0 1 1 C> 1 0` | 6 | 1 of 5 cells wrong, 11,997,928 times | `guarded_list_counter_halt_sound` |
| `0 0 1 1 C> 1 1 1 0 0 0` | 16 | 2 of 9 cells wrong, 22 times | `guarded_list_counter_halt_sound` |
| `0 0 1 1 C> 1 1 1 1 1 0 0 0` | 42 | 1 of 11 cells wrong, once; always the cell 3 to the left | `guarded_list_counter_halt_sound` |
| `0 0 1 1 0 1 1 1 F> 1 1 1 0` | 32 | 2 of 11 cells wrong, 42 times | `guarded_list_counter_halt_sound` |
| `0 0 1 1 0 1 1 0 1 1 1 F> 0` | 17 | 1 of 11 cells wrong, 5,926,845 times; always the cell 11 to the left | `guarded_list_counter_halt_sound` |
| `0 0 1 1 1 1 F> 1 1 0 1 1 0` | 36 | 3 of 11 cells wrong, 5,959,223 times | `guarded_list_counter_halt_sound` |
| `0 0 1 1 C> 1 1 1 1 1 0 1 1 0 0` | 42 | 2 of 13 cells wrong, 50 times | `guarded_list_counter_halt_sound` |

13 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `one_sided_word_stack_halt_sound`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: One table, two starts. Law proved in Rocq: a 4/3 map whose branches depend on n mod 6. Collatz-like, with a large margin so far.
- Tracker: simulated to: 2.1e79 steps

## Used here

- DeepMind's map ran here for 536,870,911 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^2,320 steps (native).
