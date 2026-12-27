# What others know about 1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_1RCHHH_1RD0LD_1LE1RF_0RA1LD_0RC0LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RA_1RCHHH_1RD0LD_1LE1RF_0RA1LD_0RC0LC.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- [PriorGuarded.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RA_1RCHHH_1RD0LD_1LE1RF_0RA1LD_0RC0LC/PriorGuarded.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^5.4 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Standalone, self-contained kernel-verified `HasOneSidedWordStackReduction target_tm` (`Option B`)
> with ZERO dependency on `PriorGuarded` or `set_option`:
> - **3 nullary control modes (`StackMode`, `3 ≤ 6`):** `mDL` (`<{{3}}`), `mAR` (`{{0}}>`),
>   `mFR` (`1 >> L {{5}}>`), eliminating 3 raw TM control states (`B = 1`, `C = 2`, `E = 4`;
>   witness `q_elim = 1`).
> - **Left-side word-stack alphabet (`TokL`, `2 ≤ 5`, nowhere-dense `NoFactor [0, 0, 1]`):**
>   `L01 = [0, 1]` (designated `tL`), `L1 = [1]`. All `stride = 1, offset = 1, base = []`.
> - **Right-side word-stack alphabet (`TokR`, `3 ≤ 5`, dense binary):**
>   `R0 = [0]`, `R1 = [1]`, `R001 = [0, 0, 1]` (designated `tR`). All `stride = 1, offset = 1, base = []`.
> - **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47` on `.leftSide`):**
>   every structural invariant is purely local (`winOkL`, `winOkR`, `tailOkR`).
> - **Bilateral `PopsTop` multi-cell sweeps on the real blank-tape orbit:**
>   - `orbit_word_sweep_L` (`tL = .L01`, `d = 4 ≥ 3`): `k_orbL = 70` (`mDL → mDL`).
>   - `orbit_word_sweep_R` (`tR = .R001`, `d = 3 ≥ 3`): `k_orbR = 307` (`mFR → mFR`).
> - **Exact halting exit-gate soundness (`step_none_halts`):** `n_h = 1 ≤ 64`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 5 longer or further statements are only in the file.

```text
init_reaches_guarded_list_counter_system
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start)
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
ms_1_R
    {q q' : Fin 6} {h b : Fin 2} {l r : tape} (hM : target_tm q h = some (some q', Stmt.write b Dir.right)) : multiStep target_tm (l {{q}}> (h >> r)) 1 = some ((b >> l) {{q'}}> r)
step_DL_01_one
    (l r : tape) : multiStep target_tm ((0 >> 1 >> l) <{{3}} r) 2 = some (l <{{3}} (1 >> 1 >> r))
walk_DL_01
    (m : ℕ) (l r : tape) : multiStep target_tm ((([01] ^ m) +> l) <{{3}} r) (2 * m) = some (l <{{3}} (([1] ^ (2 * m)) +> r))
walk_AR_1
    (m : ℕ) (l r : tape) : multiStep target_tm (l {{0}}> (([1] ^ m) +> r)) m = some ((([1] ^ m) +> l) {{0}}> r)
step_mDL_sound
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hvL : validL L = true) (hvR : validR R = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepMacro ⟨.mDL, L, R⟩ = some s') : validState s' = true ∧ ∃ k, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mDL, L, R⟩ s' k ∧ multiStep target_tm (evalListCounterCfg ⟨.mDL, L, R⟩) k = some (evalListCounterCfg s')
step_mFR_sound
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hvL : validL L = true) (hvR : validR R = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepMacro ⟨.mFR, L, R⟩ = some s') : validState s' = true ∧ ∃ k, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mFR, L, R⟩ s' k ∧ multiStep target_tm (evalListCounterCfg ⟨.mFR, L, R⟩) k = some (evalListCounterCfg s')
step_mAR_sound
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hvL : validL L = true) (hvR : validR R = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepMacro ⟨.mAR, L, R⟩ = some s') : validState s' = true ∧ ∃ k, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mAR, L, R⟩ s' k ∧ multiStep target_tm (evalListCounterCfg ⟨.mAR, L, R⟩) k = some (evalListCounterCfg s')
guarded_list_counter_step_sound
    ∀ s s', sys.validState s = true → sys.stepMacro s = some s' → sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k_step ∧ multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s')
guarded_list_counter_halt_sound
    ∀ s, sys.validState s = true → sys.stepMacro s = none → ∃ k_halt cfg_h, k_halt ≤ 64 ∧ multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧ (step target_tm cfg_h).isNone
orbit_sw_witness
    ∃ n_sw s_sw s_sw' k_sw, n_sw ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧ sys.stepMacro s_sw = some s_sw' ∧ 12 ≤ k_sw ∧ multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧ ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨ (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R))
parametric_sweep_family
    ∃ sf : ℕ → GLCState ListCounterMode TokL TokR, ∀ n : ℕ, sys.validState (sf n) = true ∧ ∃ s' k_fam, sys.stepMacro (sf n) = some s' ∧ n + 2 ≤ k_fam ∧ multiStep target_tm (evalListCounterCfg (sf n)) k_fam = some (evalListCounterCfg s') ∧ ((ConsumesTopCounter sys.specL (sf n).L s'.L ∧ n + 1 ≤ topRecordBitLen sys.specL (sf n).L) ∨ (ConsumesTopCounter sys.specR (sf n).R s'.R ∧ n + 1 ≤ topRecordBitLen sys.specR (sf n).R))
mstep_0
    (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c
sweep_DL_L01
    (k : ℕ) (L R : tape) : (((([01] ^ k) +> L) <{{3}} R)) [target_tm]⊢^{2 * k} (L <{{3}} (([1] ^ (2 * k)) +> R))
sweep_FR_R001
    (k : ℕ) (L R : tape) : ((1 >> L) {{5}}> (([001] ^ k) +> R)) [target_tm]⊢^{3 * k} ((1 >> (([101] ^ k) +> L)) {{5}}> R)
sweep_AR_R1
    (k : ℕ) (L R : tape) : (L {{0}}> (([1] ^ k) +> R)) [target_tm]⊢^{k} (((([1] ^ k) +> L) {{0}}> R))
tm_DL_nil
    (R : tape) : ((blank <{{3}} R) [target_tm]⊢^{3} ((1 >> default) {{0}}> R))
tm_DL_1
    (L R : tape) : (((1 >> L) <{{3}} R) [target_tm]⊢^{1} ((1 >> L) {{5}}> R))
tm_FR_000
    (L R : tape) : (((1 >> L) {{5}}> (0 >> 0 >> 0 >> R)) [target_tm]⊢^{6} (L <{{3}} (1 >> 1 >> 1 >> 1 >> R)))
tm_FR_1
    (L R : tape) : (((1 >> L) {{5}}> (1 >> R)) [target_tm]⊢^{2} (L <{{3}} (0 >> 0 >> R)))
tm_FR_01
    (L R : tape) : (((1 >> L) {{5}}> (0 >> 1 >> R)) [target_tm]⊢^{4} (L <{{3}} (1 >> 1 >> 0 >> R)))
tm_AR_0000
    (L R : tape) : ((L {{0}}> (0 >> 0 >> 0 >> 0 >> R)) [target_tm]⊢^{5} ((1 >> 1 >> L) <{{3}} (1 >> 1 >> R)))
tm_AR_001
    (L R : tape) : ((L {{0}}> (0 >> 0 >> 1 >> R)) [target_tm]⊢^{3} ((1 >> 1 >> L) <{{3}} (0 >> R)))
tm_AR_0001
    (L R : tape) : (L {{0}}> (0 >> 0 >> 0 >> 1 >> R)) [target_tm]⊢^{4} ((1 >> 1 >> 1 >> 1 >> L) {{5}}> R)
one_sided_word_stack_step_sound
    ∀ s s', evalOneSidedValid guardSpec s = true → stepStack s = some s' → evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode) (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R) (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R) s.L s'.L s.R s'.R n ∧ (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧ (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧ ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')
one_sided_word_stack_halt_sound
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 0 1` | 1 | 1 of 1 cells wrong, 1,010 times | `guarded_list_counter_halt_sound` |
| `0 0 0 1 1 1 A> 0 0 0 0 0 0 0 0 0 0` | 121 | 3 of 15 cells wrong, 2 times | `guarded_list_counter_halt_sound` |
| `0 0 0 0 1 F> 0 0 0 0 0 0 0 0 0 0 0 1 1` | 172 | 3 of 17 cells wrong, once | `guarded_list_counter_halt_sound` |
| `0 0 0 0 1 F> 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0` | 184 | 1 of 20 cells wrong, once; always the cell 2 to the right | `guarded_list_counter_halt_sound` |
| `0001111111 A> 0000000000000000` | 237 | 6 of 25 cells wrong, once | `guarded_list_counter_halt_sound` |
| `001010101010101010101 F> 00001` | 50 | 1 of 25 cells wrong, 17,408 times | `guarded_list_counter_halt_sound` |
| `000010101 F> 0000000000000000000000` | 340 | 2 of 30 cells wrong, 37 times | `guarded_list_counter_halt_sound` |
| `000011111111111 F> 000000000000000000` | 584 | 2 of 32 cells wrong, once | `guarded_list_counter_halt_sound` |

7 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `one_sided_word_stack_halt_sound`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Tracker: simulated to: 1.8e14 steps

## Used here

- DeepMind's map ran here for 570,425,343 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^17.5 steps (trusted).
