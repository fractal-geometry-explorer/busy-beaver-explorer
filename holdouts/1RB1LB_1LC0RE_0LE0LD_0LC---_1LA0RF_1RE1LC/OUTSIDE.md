# What others know about 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LB_1LC0RE_0LE0LD_0LCHHH_1LA0RF_1RE1LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1LB_1LC0RE_0LE0LD_0LCHHH_1LA0RF_1RE1LC.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- [PriorGuarded.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1LB_1LC0RE_0LE0LD_0LCHHH_1LA0RF_1RE1LC/PriorGuarded.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^38.8 steps (7 December snapshot, method not stated).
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
    (L R : tape) : multiStep target_tm (cfgR 2 L (0 >> R)) 1 = some (cfgR 4 (0 >> L) R)
step_B_10
    (L R : tape) : multiStep target_tm (cfgR 2 L (1 >> 0 >> R)) 2 = some (cfgR 2 (0 >> 0 >> L) R)
step_B_100
    (L R : tape) : multiStep target_tm (cfgR 2 L (1 >> 0 >> 0 >> R)) 3 = some (cfgR 4 (0 >> 0 >> 0 >> L) R)
step_C_1
    (L R : tape) : multiStep target_tm (cfgR 4 L (1 >> R)) 1 = some (cfgL 5 L (0 >> R))
step_C_011
    (L R : tape) : multiStep target_tm (cfgR 4 L (0 >> 1 >> 1 >> R)) 4 = some (cfgL 5 (1 >> L) (0 >> 0 >> R))
step_C_010
    (L R : tape) : multiStep target_tm (cfgR 4 L (0 >> 1 >> 0 >> R)) 3 = some (cfgR 2 (1 >> 1 >> 1 >> L) R)
step_C_0100
    (L R : tape) : multiStep target_tm (cfgR 4 L (0 >> 1 >> 0 >> 0 >> R)) 4 = some (cfgR 4 (0 >> 1 >> 1 >> 1 >> L) R)
step_C_00_start
    (L R : tape) : multiStep target_tm (cfgR 4 L (0 >> 0 >> R)) 3 = some (cfgL 4 L (0 >> 1 >> R))
step_CL_0
    (L R : tape) : multiStep target_tm (cfgL 4 (0 >> L) (0 >> R)) 3 = some (cfgL 4 L (0 >> 1 >> R))
step_CL_1
    (L R : tape) : multiStep target_tm (cfgL 4 (1 >> L) R) 1 = some (cfgL 5 L (0 >> R))
step_EL_1
    (L R : tape) : multiStep target_tm (cfgL 5 (1 >> L) R) 1 = some (cfgR 2 (1 >> L) R)
step_EL_01
    (L R : tape) : multiStep target_tm (cfgL 5 (0 >> 1 >> L) R) 2 = some (cfgL 5 L (0 >> 1 >> R))
step_EL_011
    (L R : tape) : multiStep target_tm (cfgL 5 (0 >> 1 >> 1 >> L) R) 7 = some (cfgL 5 L (0 >> 1 >> 0 >> R))
step_EL_0111
    (L R : tape) : multiStep target_tm (cfgL 5 (0 >> 1 >> 1 >> 1 >> L) R) 12 = some (cfgL 5 L (0 >> 1 >> 0 >> 0 >> R))
step_EL_00_0
    (L R : tape) : multiStep target_tm (cfgL 5 (0 >> 0 >> L) (0 >> R)) 4 = some (cfgR 2 (1 >> 1 >> 1 >> L) R)
step_EL_00_1
    (L R : tape) : multiStep target_tm (cfgL 5 (0 >> 0 >> L) (1 >> R)) 6 = some (cfgR 2 (1 >> L) (0 >> 0 >> R))
step_EL_00_00000
    (L R : tape) : multiStep target_tm (cfgL 5 (0 >> 0 >> L) (0 >> 0 >> 0 >> 0 >> 0 >> R)) 30 = some (cfgR 2 (1 >> L) (0 >> 1 >> 0 >> 0 >> 1 >> 1 >> R))
step_EL_0011_one
    (L R : tape) : multiStep target_tm (cfgL 5 (1 >> L) (0 >> 0 >> 1 >> 1 >> R)) 6 = some (cfgL 5 (1 >> 0 >> 1 >> L) (0 >> 0 >> R))
step_EL_1_0
    (L R : tape) : multiStep target_tm (cfgL 5 (1 >> L) (0 >> R)) 2 = some (cfgR 4 (0 >> 1 >> L) R)
step_EL_0000_10
    (L R : tape) : multiStep target_tm (cfgL 5 (0 >> 0 >> 0 >> 0 >> L) (1 >> 0 >> R)) 18 = some (cfgR 2 (1 >> 1 >> 1 >> L) (0 >> 1 >> 1 >> R))
step_EL_0000_1_nil
    (L : tape) : multiStep target_tm (cfgL 5 (0 >> 0 >> 0 >> 0 >> L) (1 >> default)) 18 = some (cfgR 2 (1 >> 1 >> 1 >> L) (0 >> 1 >> 1 >> default))
sweep_C_0100
    ∀ (n : ℕ) (L R : tape), multiStep target_tm (cfgR 4 L (([0100] ^ n) +> R)) (4 * n) = some (cfgR 4 (([0111] ^ n) +> L) R)
sweep_EL_0111
    ∀ (n : ℕ) (L R : tape), multiStep target_tm (cfgL 5 (([0111] ^ n) +> L) R) (12 * n) = some (cfgL 5 L (([0100] ^ n) +> R))
sweep_EL_01
    ∀ (n : ℕ) (L R : tape), multiStep target_tm (cfgL 5 (([01] ^ n) +> L) R) (2 * n) = some (cfgL 5 L (([01] ^ n) +> R))
sweep_CL_0
    ∀ (z : ℕ) (L R : tape), multiStep target_tm (cfgL 4 (([0] ^ z) +> L) (0 >> R)) (3 * z) = some (cfgL 4 L (0 >> (([1] ^ z) +> R)))
sweep_CR_00
    (z : ℕ) (L R : tape) : multiStep target_tm (cfgR 4 (([0] ^ z) +> (1 >> L)) (0 >> 0 >> R)) (3 * z + 4) = some (cfgL 5 L (0 >> 0 >> (([1] ^ (z + 1)) +> R)))
sweep_EL_0011
    ∀ (m : ℕ) (L R : tape), multiStep target_tm (cfgL 5 (1 >> L) (0 >> 0 >> (([11] ^ m) +> R))) (6 * m) = some (cfgL 5 (([10] ^ m) +> (1 >> L)) (0 >> 0 >> R))
sweep_CR_k1
    (m : ℕ) (hm : 1 ≤ m) (L R : tape) : multiStep target_tm (cfgR 4 (([0] ^ (2 * m - 1)) +> (1 >> 1 >> 1 >> L)) (0 >> 0 >> R)) (12 * m + 3) = some (cfgR 4 (0 >> (([10] ^ m) +> (1 >> 1 >> L))) (0 >> R))
sweep_CR_after_k1
    (m : ℕ) (hm : 1 ≤ m) (L R : tape) : multiStep target_tm (cfgR 4 (0 >> (([10] ^ m) +> (1 >> 1 >> L))) (0 >> 0 >> R)) (2 * m + 12) = some (cfgL 5 L (0 >> 1 >> 0 >> 0 >> (([10] ^ (m - 1)) +> (0 >> 1 >> 1 >> R))))
sweep_CR_full_zero
    (m dL : ℕ) (hm : 1 ≤ m) (L R : tape) : multiStep target_tm (cfgR 4 (([0] ^ (2 * m - 1)) +> (1 >> 1 >> 1 >> (([0111] ^ dL) +> L))) (0 >> 0 >> 0 >> R)) (14 * m + 12 * dL + 15) = some (cfgL 5 L (([0100] ^ (dL + 1)) +> (([10] ^ (m - 1)) +> (0 >> 1 >> 1 >> R))))
step_sound_cSweepNil
    (A : List (TokR × ℕ)) (hA : validA_mode .mCL A = true) {s' : GLCState ListCounterMode TokL TokR} (hs : cSweepNil A = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR (mkState .mCL A []) s' k_step ∧ multiStep target_tm (evalListCounterCfg (mkState .mCL A [])) k_step = some (evalListCounterCfg s')
step_sound_mB_B0001
    (A : List (TokR × ℕ)) (d : ℕ) (Bs : List (TokL × ℕ)) (hA : validA_mode .mBL A = true) (hB : validB ((.L0001, d) :: Bs) = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepB_B0001_aux (pushA0 1 A) d Bs = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR (mkState .mBL A ((.L0001, d) :: Bs)) s' k_step ∧ multiStep target_tm (evalListCounterCfg (mkState .mBL A ((.L0001, d) :: Bs))) k_step = some (evalListCounterCfg s')
step_sound_mB
    (A : List (TokR × ℕ)) (B : List (TokL × ℕ)) (hA : validA_mode .mBL A = true) (hB : validB B = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepB A B = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR (mkState .mBL A B) s' k_step ∧ multiStep target_tm (evalListCounterCfg (mkState .mBL A B)) k_step = some (evalListCounterCfg s')
step_sound_mC_zero_B0001
    (A : List (TokR × ℕ)) (d : ℕ) (Bs : List (TokL × ℕ)) (hA : validA_mode .mCL A = true) (hB : validB ((.L0001, d) :: Bs) = true) {s' : GLCState ListCounterMode TokL TokR} (hs : cSweepZero A (pushB1 1 (decB0001 d Bs)) = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR (mkState .mCL A ((.L0001, d) :: Bs)) s' k_step ∧ multiStep target_tm (evalListCounterCfg (mkState .mCL A ((.L0001, d) :: Bs))) k_step = some (evalListCounterCfg s')
step_sound_mC_zero_B0_B0001
    (A : List (TokR × ℕ)) (d2 : ℕ) (Bs2 : List (TokL × ℕ)) (hA : validA_mode .mCL A = true) (hB : validB ((.L0, 0) :: (.L0001, d2) :: Bs2) = true) {s' : GLCState ListCounterMode TokL TokR} (hs : cSweepZero A (pushB_01 (match d2 with | 0 => Bs2 | d2' + 1 => (.L0001, d2') :: Bs2)) = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR (mkState .mCL A ((.L0, 0) :: (.L0001, d2) :: Bs2)) s' k_step ∧ multiStep target_tm (evalListCounterCfg (mkState .mCL A ((.L0, 0) :: (.L0001, d2) :: Bs2))) k_step = some (evalListCounterCfg s')
step_sound_mC
    (A : List (TokR × ℕ)) (B : List (TokL × ℕ)) (hA : validA_mode .mCL A = true) (hB : validB B = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepC A B = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR (mkState .mCL A B) s' k_step ∧ multiStep target_tm (evalListCounterCfg (mkState .mCL A B)) k_step = some (evalListCounterCfg s')
step_sound_mE
    (A : List (TokR × ℕ)) (B : List (TokL × ℕ)) (hA : validA_mode .mER A = true) (hB : validB B = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepE A B = some s') : sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR (mkState .mER A B) s' k_step ∧ multiStep target_tm (evalListCounterCfg (mkState .mER A B)) k_step = some (evalListCounterCfg s')
guarded_list_counter_step_sound
    ∀ s s', sys.validState s = true → sys.stepMacro s = some s' → sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k_step ∧ multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s')
halt_sound_core
    (m : ListCounterMode) (A : List (TokR × ℕ)) (B : List (TokL × ℕ)) (hA : validA_mode m A = true) (hB : validB B = true) (hs : stepMacro (mkState m A B) = none) : ∃ k_halt cfg_h, k_halt ≤ 64 ∧ multiStep target_tm (evalListCounterCfg (mkState m A B)) k_halt = some cfg_h ∧ (step target_tm cfg_h).isNone
guarded_list_counter_halt_sound
    ∀ s, sys.validState s = true → sys.stepMacro s = none → ∃ k_halt cfg_h, k_halt ≤ 64 ∧ multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧ (step target_tm cfg_h).isNone
orbit_sw_multi
    multiStep target_tm (evalListCounterCfg orbitSt_65) 60 = some (evalListCounterCfg orbitSt_65_next)
orbit_sw_witness
    ∃ n_sw s_sw s_sw' k_sw, n_sw ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧ sys.stepMacro s_sw = some s_sw' ∧ 12 ≤ k_sw ∧ multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧ ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨ (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R))
parametric_sweep_family
    ∃ s_fam : ℕ → GLCState ListCounterMode TokL TokR, ∀ n : ℕ, sys.validState (s_fam n) = true ∧ ∃ s' k_fam, sys.stepMacro (s_fam n) = some s' ∧ n + 2 ≤ k_fam ∧ multiStep target_tm (evalListCounterCfg (s_fam n)) k_fam = some (evalListCounterCfg s') ∧ ((ConsumesTopCounter sys.specL (s_fam n).L s'.L ∧ n + 1 ≤ topRecordBitLen sys.specL (s_fam n).L) ∨ (ConsumesTopCounter sys.specR (s_fam n).R s'.R ∧ n + 1 ≤ topRecordBitLen sys.specR (s_fam n).R))
step_sound_raw
    (s s' : GuardedStackState StackMode TokL TokR) (hv : evalOneSidedValid guardSpec s = true) (hs : PriorGuarded.stepMacro (toGLC s) = some (toGLC s')) : evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode) 0 0 0 0 s.L s'.L s.R s'.R n ∧ (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧ (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧ ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')
step_mCL_01_nil
    (r : tape) : multiStep target_tm ((0 >> 1 >> blank) <{{4}} r) 4 = some (blank <{{4}} ([0111] +> r))
local_step_mER_0111
    (l r : tape) : multiStep target_tm (l {{5}}> (0 >> 1 >> 1 >> 1 >> r)) 12 = some ((0 >> 1 >> 0 >> 0 >> l) {{5}}> r)
local_step_mER_R0111
    (d : ℕ) (l r : tape) : multiStep target_tm (l {{5}}> (([0111] ^ (d + 1)) +> r)) (12 * (d + 1)) = some ((([0100] ^ (d + 1)) +> l) {{5}}> r)
one_sided_word_stack_halt_sound
    (s : GuardedStackState StackMode TokL TokR) (hv : evalOneSidedValid guardSpec s = true) (hh : stepStack s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 C> 1` | 1 | 1 of 1 cells wrong, 21,552 times | `halt_sound_core`, `guarded_list_counter_halt_sound` |
| `1 1 0 0 E> 0 1 1` | 10 | 1 of 6 cells wrong, 4,860 times | `halt_sound_core`, `guarded_list_counter_halt_sound` |
| `1 0 0 E> 0 0 0 0 0 0 1 1 1 1 0 0` | 81 | 4 of 14 cells wrong, 13 times | `guarded_list_counter_halt_sound` |
| `1 1 0 1 0 0 0 1 0 0 E> 0 1 0 0 0 0` | 64 | 4 of 15 cells wrong, 25 times | `halt_sound_core` |
| `1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 E> 0 1 1 0 0 0 0` | 218 | 3 of 22 cells wrong, once | `halt_sound_core` |
| `10001000100000000 F> 0000000000` | 663 | 6 of 26 cells wrong, 40 times | `guarded_list_counter_halt_sound` |
| `000000 E> 0111111111110000000000` | 589 | 5 of 27 cells wrong, once | `halt_sound_core`, `guarded_list_counter_halt_sound` |
| `110111100 F> 0001111111100000000` | 315 | 7 of 27 cells wrong, 24 times | `guarded_list_counter_halt_sound` |

12 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `one_sided_word_stack_halt_sound`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: A recursive counter: the last block grows 7/5 per sweep. A halt needs a small cluster of blocks fed a wrong carry.
- Tracker: simulated to: 5.1e26 steps

## Used here

- DeepMind's map ran here for 503,316,479 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^22.9 steps (trusted).
- DeepMind states a deeper reach (10^38.8).
