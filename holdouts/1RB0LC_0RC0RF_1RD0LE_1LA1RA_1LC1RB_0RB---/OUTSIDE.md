# What others know about 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RBHHH.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- [PriorGuarded.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RBHHH/PriorGuarded.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^42.5 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> ### 5. Canonicality (`MergedCounterSide`, `AnchoredCounterSide`), Injectivity & `IsTrulyNowhereDenseFamily`

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 9 longer or further statements are only in the file.

```text
init_reaches_guarded_list_counter_system
    ReachesPlus target_tm (init []) (evalListCounterCfg startState)
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
mstep_0
    (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c
multiStep_one_of_step
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : step target_tm c₁ = some c₂) : multiStep target_tm c₁ 1 = some c₂
step_B_0
    (L R : tape) : multiStep target_tm (cfgR 1 L (0 >> R)) 1 = some (cfgR 2 (0 >> L) R)
step_B_10
    (L R : tape) : multiStep target_tm (cfgR 1 L (1 >> 0 >> R)) 2 = some (cfgR 1 (0 >> 0 >> L) R)
step_B_100
    (L R : tape) : multiStep target_tm (cfgR 1 L (1 >> 0 >> 0 >> R)) 3 = some (cfgR 2 (0 >> 0 >> 0 >> L) R)
step_C_1
    (L R : tape) : multiStep target_tm (cfgR 2 L (1 >> R)) 1 = some (cfgL 4 L (0 >> R))
step_C_011
    (L R : tape) : multiStep target_tm (cfgR 2 L (0 >> 1 >> 1 >> R)) 4 = some (cfgL 4 (1 >> L) (0 >> 0 >> R))
step_C_010
    (L R : tape) : multiStep target_tm (cfgR 2 L (0 >> 1 >> 0 >> R)) 3 = some (cfgR 1 (1 >> 1 >> 1 >> L) R)
step_C_0100
    (L R : tape) : multiStep target_tm (cfgR 2 L (0 >> 1 >> 0 >> 0 >> R)) 4 = some (cfgR 2 (0 >> 1 >> 1 >> 1 >> L) R)
step_C_00_start
    (L R : tape) : multiStep target_tm (cfgR 2 L (0 >> 0 >> R)) 3 = some (cfgL 2 L (0 >> 1 >> R))
step_CL_0
    (L R : tape) : multiStep target_tm (cfgL 2 (0 >> L) (0 >> R)) 3 = some (cfgL 2 L (0 >> 1 >> R))
step_CL_1
    (L R : tape) : multiStep target_tm (cfgL 2 (1 >> L) R) 1 = some (cfgL 4 L (0 >> R))
step_EL_1
    (L R : tape) : multiStep target_tm (cfgL 4 (1 >> L) R) 1 = some (cfgR 1 (1 >> L) R)
step_EL_01
    (L R : tape) : multiStep target_tm (cfgL 4 (0 >> 1 >> L) R) 2 = some (cfgL 4 L (0 >> 1 >> R))
step_EL_011
    (L R : tape) : multiStep target_tm (cfgL 4 (0 >> 1 >> 1 >> L) R) 7 = some (cfgL 4 L (0 >> 1 >> 0 >> R))
step_EL_0111
    (L R : tape) : multiStep target_tm (cfgL 4 (0 >> 1 >> 1 >> 1 >> L) R) 12 = some (cfgL 4 L (0 >> 1 >> 0 >> 0 >> R))
step_EL_00_0
    (L R : tape) : multiStep target_tm (cfgL 4 (0 >> 0 >> L) (0 >> R)) 4 = some (cfgR 1 (1 >> 1 >> 1 >> L) R)
step_EL_00_1
    (L R : tape) : multiStep target_tm (cfgL 4 (0 >> 0 >> L) (1 >> R)) 6 = some (cfgR 1 (1 >> L) (0 >> 0 >> R))
step_EL_00_00000
    (L R : tape) : multiStep target_tm (cfgL 4 (0 >> 0 >> L) (0 >> 0 >> 0 >> 0 >> 0 >> R)) 30 = some (cfgR 1 (1 >> L) (0 >> 1 >> 0 >> 0 >> 1 >> 1 >> R))
step_EL_0011_one
    (L R : tape) : multiStep target_tm (cfgL 4 (1 >> L) (0 >> 0 >> 1 >> 1 >> R)) 6 = some (cfgL 4 (1 >> 0 >> 1 >> L) (0 >> 0 >> R))
step_EL_1_0
    (L R : tape) : multiStep target_tm (cfgL 4 (1 >> L) (0 >> R)) 2 = some (cfgR 2 (0 >> 1 >> L) R)
step_EL_0000_10
    (L R : tape) : multiStep target_tm (cfgL 4 (0 >> 0 >> 0 >> 0 >> L) (1 >> 0 >> R)) 18 = some (cfgR 1 (1 >> 1 >> 1 >> L) (0 >> 1 >> 1 >> R))
step_EL_0000_1_nil
    (L : tape) : multiStep target_tm (cfgL 4 (0 >> 0 >> 0 >> 0 >> L) (1 >> default)) 18 = some (cfgR 1 (1 >> 1 >> 1 >> L) (0 >> 1 >> 1 >> default))
sweep_C_0100
    ∀ (n : ℕ) (L R : tape), multiStep target_tm (cfgR 2 L (([0100] ^ n) +> R)) (4 * n) = some (cfgR 2 (([0111] ^ n) +> L) R)
sweep_EL_0111
    ∀ (n : ℕ) (L R : tape), multiStep target_tm (cfgL 4 (([0111] ^ n) +> L) R) (12 * n) = some (cfgL 4 L (([0100] ^ n) +> R))
sweep_EL_01
    ∀ (n : ℕ) (L R : tape), multiStep target_tm (cfgL 4 (([01] ^ n) +> L) R) (2 * n) = some (cfgL 4 L (([01] ^ n) +> R))
sweep_CL_0
    ∀ (z : ℕ) (L R : tape), multiStep target_tm (cfgL 2 (([0] ^ z) +> L) (0 >> R)) (3 * z) = some (cfgL 2 L (0 >> (([1] ^ z) +> R)))
sweep_CR_00
    (z : ℕ) (L R : tape) : multiStep target_tm (cfgR 2 (([0] ^ z) +> (1 >> L)) (0 >> 0 >> R)) (3 * z + 4) = some (cfgL 4 L (0 >> 0 >> (([1] ^ (z + 1)) +> R)))
sweep_EL_0011
    ∀ (m : ℕ) (L R : tape), multiStep target_tm (cfgL 4 (1 >> L) (0 >> 0 >> (([11] ^ m) +> R))) (6 * m) = some (cfgL 4 (([10] ^ m) +> (1 >> L)) (0 >> 0 >> R))
sweep_CR_k1
    (m : ℕ) (hm : 1 ≤ m) (L R : tape) : multiStep target_tm (cfgR 2 (([0] ^ (2 * m - 1)) +> (1 >> 1 >> 1 >> L)) (0 >> 0 >> R)) (12 * m + 3) = some (cfgR 2 (0 >> (([10] ^ m) +> (1 >> 1 >> L))) (0 >> R))
sweep_CR_after_k1
    (m : ℕ) (hm : 1 ≤ m) (L R : tape) : multiStep target_tm (cfgR 2 (0 >> (([10] ^ m) +> (1 >> 1 >> L))) (0 >> 0 >> R)) (2 * m + 12) = some (cfgL 4 L (0 >> 1 >> 0 >> 0 >> (([10] ^ (m - 1)) +> (0 >> 1 >> 1 >> R))))
sweep_CR_full_zero
    (m dL : ℕ) (hm : 1 ≤ m) (L R : tape) : multiStep target_tm (cfgR 2 (([0] ^ (2 * m - 1)) +> (1 >> 1 >> 1 >> (([0111] ^ dL) +> L))) (0 >> 0 >> 0 >> R)) (14 * m + 12 * dL + 15) = some (cfgL 4 L (([0100] ^ (dL + 1)) +> (([10] ^ (m - 1)) +> (0 >> 1 >> 1 >> R))))
step_sound_cSweepNil
    (A : List (TokL × ℕ)) (hA : validA_mode .mCR A = true) {s' : GLCState ListCounterMode TokL TokR} (hs : cSweepNil A = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR (mkState .mCR A []) s' k_step ∧ multiStep target_tm (evalListCounterCfg (mkState .mCR A [])) k_step = some (evalListCounterCfg s')
step_sound_mB_B0001
    (A : List (TokL × ℕ)) (d : ℕ) (Bs : List (TokR × ℕ)) (hA : validA_mode .mBR A = true) (hB : validB ((.R0001, d) :: Bs) = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepB_B0001_aux (pushA0 1 A) d Bs = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR (mkState .mBR A ((.R0001, d) :: Bs)) s' k_step ∧ multiStep target_tm (evalListCounterCfg (mkState .mBR A ((.R0001, d) :: Bs))) k_step = some (evalListCounterCfg s')
step_sound_mB
    (A : List (TokL × ℕ)) (B : List (TokR × ℕ)) (hA : validA_mode .mBR A = true) (hB : validB B = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepB A B = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR (mkState .mBR A B) s' k_step ∧ multiStep target_tm (evalListCounterCfg (mkState .mBR A B)) k_step = some (evalListCounterCfg s')
step_sound_mC_zero_B0001
    (A : List (TokL × ℕ)) (d : ℕ) (Bs : List (TokR × ℕ)) (hA : validA_mode .mCR A = true) (hB : validB ((.R0001, d) :: Bs) = true) {s' : GLCState ListCounterMode TokL TokR} (hs : cSweepZero A (pushB1 1 (decB0001 d Bs)) = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR (mkState .mCR A ((.R0001, d) :: Bs)) s' k_step ∧ multiStep target_tm (evalListCounterCfg (mkState .mCR A ((.R0001, d) :: Bs))) k_step = some (evalListCounterCfg s')
step_sound_mC_zero_B0_B0001
    (A : List (TokL × ℕ)) (d2 : ℕ) (Bs2 : List (TokR × ℕ)) (hA : validA_mode .mCR A = true) (hB : validB ((.R0, 0) :: (.R0001, d2) :: Bs2) = true) {s' : GLCState ListCounterMode TokL TokR} (hs : cSweepZero A (pushB_01 (match d2 with | 0 => Bs2 | d2' + 1 => (.R0001, d2') :: Bs2)) = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR (mkState .mCR A ((.R0, 0) :: (.R0001, d2) :: Bs2)) s' k_step ∧ multiStep target_tm (evalListCounterCfg (mkState .mCR A ((.R0, 0) :: (.R0001, d2) :: Bs2))) k_step = some (evalListCounterCfg s')
step_sound_mC
    (A : List (TokL × ℕ)) (B : List (TokR × ℕ)) (hA : validA_mode .mCR A = true) (hB : validB B = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepC A B = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR (mkState .mCR A B) s' k_step ∧ multiStep target_tm (evalListCounterCfg (mkState .mCR A B)) k_step = some (evalListCounterCfg s')
step_sound_mE
    (A : List (TokL × ℕ)) (B : List (TokR × ℕ)) (hA : validA_mode .mEL A = true) (hB : validB B = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepE A B = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR (mkState .mEL A B) s' k_step ∧ multiStep target_tm (evalListCounterCfg (mkState .mEL A B)) k_step = some (evalListCounterCfg s')
guarded_list_counter_step_sound
    ∀ s s', sys.validState s = true → sys.stepMacro s = some s' → sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k_step ∧ multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s')
halt_sound_core
    (m : ListCounterMode) (A : List (TokL × ℕ)) (B : List (TokR × ℕ)) (hA : validA_mode m A = true) (hB : validB B = true) (hs : stepMacro (mkState m A B) = none) : ∃ k_halt cfg_h, k_halt ≤ 64 ∧ multiStep target_tm (evalListCounterCfg (mkState m A B)) k_halt = some cfg_h ∧ (step target_tm cfg_h).isNone
guarded_list_counter_halt_sound
    ∀ s, sys.validState s = true → sys.stepMacro s = none → ∃ k_halt cfg_h, k_halt ≤ 64 ∧ multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧ (step target_tm cfg_h).isNone
orbit_sw_multi
    multiStep target_tm (evalListCounterCfg orbitSt_32) 36 = some (evalListCounterCfg orbitSt_32_next)
orbit_sw_witness
    ∃ n_sw s_sw s_sw' k_sw, n_sw ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧ sys.stepMacro s_sw = some s_sw' ∧ 12 ≤ k_sw ∧ multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧ ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨ (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R))
parametric_sweep_family
    ∃ s_fam : ℕ → GLCState ListCounterMode TokL TokR, ∀ n : ℕ, sys.validState (s_fam n) = true ∧ ∃ s' k_fam, sys.stepMacro (s_fam n) = some s' ∧ n + 2 ≤ k_fam ∧ multiStep target_tm (evalListCounterCfg (s_fam n)) k_fam = some (evalListCounterCfg s') ∧ ((ConsumesTopCounter sys.specL (s_fam n).L s'.L ∧ n + 1 ≤ topRecordBitLen sys.specL (s_fam n).L) ∨ (ConsumesTopCounter sys.specR (s_fam n).R s'.R ∧ n + 1 ≤ topRecordBitLen sys.specR (s_fam n).R))
step_sound_raw
    (s s' : GuardedStackState StackMode TokL TokR) (hv : evalOneSidedValid guardSpec s = true) (hs : PriorGuarded.stepMacro (toGLC s) = some (toGLC s')) : evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode) 0 0 0 0 s.L s'.L s.R s'.R n ∧ (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧ (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧ ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')
step_mCR_01_nil
    (l : tape) : multiStep target_tm (l {{2}}> (0 >> 1 >> blank)) 4 = some ((([0111] +> l) {{2}}> blank))
local_step_mEL_0111
    (l r : tape) : multiStep target_tm ((0 >> 1 >> 1 >> 1 >> l) <{{4}} r) 12 = some (l <{{4}} (0 >> 1 >> 0 >> 0 >> r))
local_step_mEL_L0111
    (d : ℕ) (l r : tape) : multiStep target_tm ((([0111] ^ (d + 1)) +> l) <{{4}} r) (12 * (d + 1)) = some (l <{{4}} (([0100] ^ (d + 1)) +> r))
one_sided_word_stack_halt_sound
    (s : GuardedStackState StackMode TokL TokR) (hv : evalOneSidedValid guardSpec s = true) (hh : stepStack s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 1 1` | 1 | 1 of 1 cells wrong, 21,124 times | `halt_sound_core`, `guarded_list_counter_halt_sound` |
| `1 1 C> 0 0 0 1 1` | 10 | 1 of 6 cells wrong, 4,843 times | `halt_sound_core`, `guarded_list_counter_halt_sound` |
| `0 0 0 0 1 C> 0 0 0 1 0 0 0 1 0 1 1` | 64 | 4 of 15 cells wrong, 27 times | `halt_sound_core`, `guarded_list_counter_halt_sound` |
| `0 0 0 0 1 1 C> 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 1` | 218 | 3 of 22 cells wrong, once | `halt_sound_core`, `guarded_list_counter_halt_sound` |
| `000000000011111111111 C> 0000000` | 589 | 5 of 27 cells wrong, 3 times | `halt_sound_core`, `guarded_list_counter_halt_sound` |
| `0011110000000000 C> 000000000010001` | 680 | 7 of 30 cells wrong, once | `halt_sound_core`, `guarded_list_counter_halt_sound` |
| `0000000000000000100 C> 00000000000000000` | 1829 | 2 of 35 cells wrong, once | `halt_sound_core`, `guarded_list_counter_halt_sound` |
| `00000000000000001 C> 0011000000000000000` | 1823 | 1 of 35 cells wrong, once; always the cell 3 to the right | `halt_sound_core`, `guarded_list_counter_halt_sound` |

4 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `one_sided_word_stack_halt_sound`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: A recursive counter: the last block grows 7/5 per sweep. A halt needs a small cluster of blocks fed a wrong carry.
- Tracker: simulated to: 2.0e32 steps

## Used here

- DeepMind's map ran here for 805,306,367 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^469.9 steps (trusted).
