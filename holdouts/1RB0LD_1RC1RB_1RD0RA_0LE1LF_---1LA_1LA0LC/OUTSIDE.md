# What others know about 1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LD_1RC1RB_1RD0RA_0LE1LF_HHH1LA_1LA0LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LD_1RC1RB_1RD0RA_0LE1LF_HHH1LA_1LA0LC.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- [PriorGuarded.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LD_1RC1RB_1RD0RA_0LE1LF_HHH1LA_1LA0LC/PriorGuarded.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^2.3 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 28 longer or further statements are only in the file.

```text
init_reaches_guarded_list_counter_system
    ReachesPlus target_tm (init []) (evalListCounterCfg sys.start)
init_reaches_one_sided_word_stack_system
    ((init []) [target_tm]⊢⁺ evalStackCfg s₀)
step_SEP_one_1010
    (l r : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, 1 >> 0 >> 1 >> 0 >> r⟩⟩ 4 = some ⟨some 0, ⟨0, 0 >> 1 >> 1 >> 1 >> 0 >> l, r⟩⟩
step_SEP_pow1010
    (m : ℕ) (l r : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, ([1010] ^ m) +> r⟩⟩ (4 * m) = some ⟨some 0, ⟨0, 0 >> (([1110] ^ m) +> l), r⟩⟩
step_E1_one_1110
    (l r : tape) : multiStep target_tm ((1 >> 1 >> 1 >> 1 >> 0 >> l) <{{4}} (0 >> r)) 6 = some ((1 >> l) <{{4}} (0 >> 1 >> 0 >> 1 >> 0 >> r))
step_E1_pow1110
    (m : ℕ) (l r : tape) : multiStep target_tm ((1 >> (([1110] ^ m) +> l)) <{{4}} (0 >> r)) (6 * m) = some ((1 >> l) <{{4}} (0 >> (([1010] ^ m) +> r)))
raw_F10_1111_14
    (l r : tape) : multiStep target_tm ((0 >> 1 >> 1 >> 1 >> 1 >> l) <{{5}} (1 >> 0 >> r)) 14 = some ((0 >> l) <{{5}} (1 >> 0 >> 1 >> 0 >> 0 >> 0 >> r))
step_F1_pow1111
    (q : ℕ) (l r : tape) : multiStep target_tm ((0 >> (([1111] ^ q) +> l)) <{{5}} (1 >> 0 >> 1 >> 0 >> r)) (14 * q) = some ((0 >> l) <{{5}} (1 >> 0 >> 1 >> 0 >> (([0010] ^ q) +> r)))
raw_C_nil
    (l : tape) : multiStep target_tm ((1 >> 1 >> 1 >> l) {{2}}> default) 2 = some ((1 >> 1 >> 1 >> 1 >> l) <{{4}} (0 >> default)) ∧ GLCFinalStepDir target_tm ((1 >> 1 >> 1 >> l) {{2}}> default) 2 Dir.left
raw_C_1010_1
    (l r : tape) : multiStep target_tm ((1 >> 1 >> 1 >> l) {{2}}> (1 >> 0 >> 1 >> 0 >> r)) 1 = some ⟨some 0, ⟨0, 0 >> 1 >> 1 >> 1 >> l, 1 >> 0 >> r⟩⟩
raw_C_00
    (l r : tape) : multiStep target_tm ((1 >> 1 >> 1 >> l) {{2}}> (0 >> 0 >> r)) 2 = some ((1 >> 1 >> 1 >> 1 >> l) <{{4}} (0 >> r)) ∧ GLCFinalStepDir target_tm ((1 >> 1 >> 1 >> l) {{2}}> (0 >> 0 >> r)) 2 Dir.left
raw_C_01
    (l r : tape) : multiStep target_tm ((1 >> 1 >> 1 >> l) {{2}}> (0 >> 1 >> r)) 4 = some ⟨some 0, ⟨0, 0 >> 1 >> 1 >> l, 1 >> r⟩⟩
raw_C_110
    (l r : tape) : multiStep target_tm ((1 >> 1 >> 1 >> l) {{2}}> (1 >> 1 >> 0 >> r)) 3 = some ((1 >> 1 >> 1 >> l) <{{4}} (0 >> 0 >> 0 >> r)) ∧ GLCFinalStepDir target_tm ((1 >> 1 >> 1 >> l) {{2}}> (1 >> 1 >> 0 >> r)) 3 Dir.left
raw_SEP0_nil
    (l : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, default⟩⟩ 4 = some ((1 >> 1 >> 1 >> 0 >> l) <{{4}} (0 >> default)) ∧ GLCFinalStepDir target_tm ⟨some 0, ⟨0, 0 >> l, default⟩⟩ 4 Dir.left
raw_SEP0_000
    (l r : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, 0 >> 0 >> 0 >> r⟩⟩ 4 = some ((1 >> 1 >> 1 >> 0 >> l) <{{4}} (0 >> r)) ∧ GLCFinalStepDir target_tm ⟨some 0, ⟨0, 0 >> l, 0 >> 0 >> 0 >> r⟩⟩ 4 Dir.left
raw_SEP0_001
    (l r : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, 0 >> 0 >> 1 >> r⟩⟩ 6 = some ⟨some 0, ⟨0, 0 >> 1 >> 0 >> l, 1 >> r⟩⟩
raw_SEP0_010
    (l r : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, 0 >> 1 >> 0 >> r⟩⟩ 3 = some ⟨some 0, ⟨0, 0 >> 1 >> 1 >> 0 >> l, r⟩⟩
raw_SEP0_0110
    (l r : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, 0 >> 1 >> 1 >> 0 >> r⟩⟩ 5 = some ((1 >> 1 >> 0 >> l) <{{4}} (0 >> 0 >> 0 >> r)) ∧ GLCFinalStepDir target_tm ⟨some 0, ⟨0, 0 >> l, 0 >> 1 >> 1 >> 0 >> r⟩⟩ 5 Dir.left
raw_SEP0_110_nil
    (l : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, 1 >> 1 >> 0 >> default⟩⟩ 6 = some ((1 >> 1 >> 1 >> 1 >> 1 >> 0 >> l) <{{4}} (0 >> default)) ∧ GLCFinalStepDir target_tm ⟨some 0, ⟨0, 0 >> l, 1 >> 1 >> 0 >> default⟩⟩ 6 Dir.left
raw_SEP0_11000
    (l r : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, 1 >> 1 >> 0 >> 0 >> 0 >> r⟩⟩ 6 = some ((1 >> 1 >> 1 >> 1 >> 1 >> 0 >> l) <{{4}} (0 >> r)) ∧ GLCFinalStepDir target_tm ⟨some 0, ⟨0, 0 >> l, 1 >> 1 >> 0 >> 0 >> 0 >> r⟩⟩ 6 Dir.left
raw_SEP0_11001
    (l r : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, 1 >> 1 >> 0 >> 0 >> 1 >> r⟩⟩ 8 = some ⟨some 0, ⟨0, 0 >> 1 >> 1 >> 1 >> 0 >> l, 1 >> r⟩⟩
raw_SEP0_11010
    (l r : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, 1 >> 1 >> 0 >> 1 >> 0 >> r⟩⟩ 5 = some ⟨some 0, ⟨0, 0 >> 1 >> 1 >> 1 >> 1 >> 0 >> l, r⟩⟩
raw_SEP0_110110
    (l r : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, 1 >> 1 >> 0 >> 1 >> 1 >> 0 >> r⟩⟩ 7 = some ((1 >> 1 >> 1 >> 1 >> 0 >> l) <{{4}} (0 >> 0 >> 0 >> r)) ∧ GLCFinalStepDir target_tm ⟨some 0, ⟨0, 0 >> l, 1 >> 1 >> 0 >> 1 >> 1 >> 0 >> r⟩⟩ 7 Dir.left
raw_SEP1_nil
    (l : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, 1 >> 0 >> default⟩⟩ 5 = some ((1 >> 1 >> 1 >> 1 >> 0 >> l) <{{4}} (0 >> default)) ∧ GLCFinalStepDir target_tm ⟨some 0, ⟨0, 0 >> l, 1 >> 0 >> default⟩⟩ 5 Dir.left
raw_SEP1_00
    (l r : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, 1 >> 0 >> 0 >> 0 >> r⟩⟩ 5 = some ((1 >> 1 >> 1 >> 1 >> 0 >> l) <{{4}} (0 >> r)) ∧ GLCFinalStepDir target_tm ⟨some 0, ⟨0, 0 >> l, 1 >> 0 >> 0 >> 0 >> r⟩⟩ 5 Dir.left
raw_SEP1_01
    (l r : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, 1 >> 0 >> 0 >> 1 >> r⟩⟩ 7 = some ⟨some 0, ⟨0, 0 >> 1 >> 1 >> 0 >> l, 1 >> r⟩⟩
raw_SEP1_110
    (l r : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, 1 >> 0 >> 1 >> 1 >> 0 >> r⟩⟩ 6 = some ((1 >> 1 >> 1 >> 0 >> l) <{{4}} (0 >> 0 >> 0 >> r)) ∧ GLCFinalStepDir target_tm ⟨some 0, ⟨0, 0 >> l, 1 >> 0 >> 1 >> 1 >> 0 >> r⟩⟩ 6 Dir.left
raw_E1_0_to_C
    (l r : tape) : multiStep target_tm ((1 >> 0 >> l) <{{4}} (0 >> r)) 4 = some ((1 >> 1 >> 1 >> l) {{2}}> r) ∧ GLCFinalStepDir target_tm ((1 >> 0 >> l) <{{4}} (0 >> r)) 4 Dir.right
raw_E1_0_10
    (l r : tape) : multiStep target_tm ((1 >> 0 >> l) <{{4}} (0 >> 1 >> 0 >> r)) 5 = some ⟨some 0, ⟨0, 0 >> 1 >> 1 >> 1 >> l, r⟩⟩ ∧ GLCFinalStepDir target_tm ((1 >> 0 >> l) <{{4}} (0 >> 1 >> 0 >> r)) 5 Dir.right
raw_E1_100_halt
    (l r : tape) : ∃ cfg_h, multiStep target_tm ((1 >> 1 >> 0 >> 0 >> l) <{{4}} (0 >> r)) 3 = some cfg_h ∧ (step target_tm cfg_h).isNone
raw_E1_101
    (l r : tape) : multiStep target_tm ((1 >> 1 >> 0 >> 1 >> l) <{{4}} (0 >> r)) 3 = some ((1 >> l) <{{4}} (0 >> 0 >> 1 >> 0 >> r))
raw_E1_110
    (l r : tape) : multiStep target_tm ((1 >> 1 >> 1 >> 0 >> l) <{{4}} (0 >> r)) 3 = some ((0 >> l) <{{5}} (1 >> 0 >> 1 >> 0 >> r))
raw_E1_1111
    (l r : tape) : multiStep target_tm ((1 >> 1 >> 1 >> 1 >> 1 >> l) <{{4}} (0 >> r)) 9 = some ⟨some 0, ⟨0, 0 >> 1 >> 1 >> 1 >> 0 >> l, r⟩⟩ ∧ GLCFinalStepDir target_tm ((1 >> 1 >> 1 >> 1 >> 1 >> l) <{{4}} (0 >> r)) 9 Dir.right
raw_F1_0_to_C
    (l r : tape) : multiStep target_tm ((0 >> 0 >> l) <{{5}} (1 >> 0 >> r)) 5 = some ((1 >> 1 >> 1 >> 1 >> l) {{2}}> r) ∧ GLCFinalStepDir target_tm ((0 >> 0 >> l) <{{5}} (1 >> 0 >> r)) 5 Dir.right
raw_F1_0_10
    (l r : tape) : multiStep target_tm ((0 >> 0 >> l) <{{5}} (1 >> 0 >> 1 >> 0 >> r)) 6 = some ⟨some 0, ⟨0, 0 >> 1 >> 1 >> 1 >> 1 >> l, r⟩⟩ ∧ GLCFinalStepDir target_tm ((0 >> 0 >> l) <{{5}} (1 >> 0 >> 1 >> 0 >> r)) 6 Dir.right
raw_F1_100_halt
    (l r : tape) : ∃ cfg_h, multiStep target_tm ((0 >> 1 >> 0 >> 0 >> l) <{{5}} (1 >> 0 >> r)) 3 = some cfg_h ∧ (step target_tm cfg_h).isNone
raw_F1_101
    (l r : tape) : multiStep target_tm ((0 >> 1 >> 0 >> 1 >> l) <{{5}} (1 >> 0 >> r)) 3 = some ((1 >> l) <{{4}} (0 >> 0 >> 1 >> 1 >> 0 >> r))
raw_F1_110
    (l r : tape) : multiStep target_tm ((0 >> 1 >> 1 >> 0 >> l) <{{5}} (1 >> 0 >> r)) 3 = some ((0 >> l) <{{5}} (1 >> 0 >> 1 >> 1 >> 0 >> r))
raw_F1_1110
    (l r : tape) : multiStep target_tm ((0 >> 1 >> 1 >> 1 >> 0 >> l) <{{5}} (1 >> 0 >> r)) 6 = some ((1 >> l) <{{4}} (0 >> 1 >> 0 >> 1 >> 1 >> 0 >> r))
step_mC_sound
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hvL : validL L = true) (hvR : validR R = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepMC L R = some s') : validState s' = true ∧ ∃ k, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mC, L, R⟩ s' k ∧ multiStep target_tm (evalListCounterCfg ⟨.mC, L, R⟩) k = some (evalListCounterCfg s')
step_mSEP1_sound
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hvL : validL L = true) (hvR : validR R = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepMSEP1 L R = some s') : validState s' = true ∧ ∃ k, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mSEP1, L, R⟩ s' k ∧ multiStep target_tm (evalListCounterCfg ⟨.mSEP1, L, R⟩) k = some (evalListCounterCfg s')
step_mSEP0_sound
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hvL : validL L = true) (hvR : validR R = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepMSEP0 L R = some s') : validState s' = true ∧ ∃ k, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨.mSEP0, L, R⟩ s' k ∧ multiStep target_tm (evalListCounterCfg ⟨.mSEP0, L, R⟩) k = some (evalListCounterCfg s')
raw_popLZeroE1
    (has1 : Bool) (L1 : List (TokL × ℕ)) (R : List (TokR × ℕ)) : multiStep target_tm ((1 >> 0 >> encCounterHalf specL L1) <{{4}} (0 >> (if has1 then 1 >> 0 >> encCounterHalf specR R else encCounterHalf specR R))) (if has1 then 5 else 4) = some (evalListCounterCfg (popLZeroE1 has1 L1 R)) ∧ GLCFinalStepDir target_tm ((1 >> 0 >> encCounterHalf specL L1) <{{4}} (0 >> (if has1 then 1 >> 0 >> encCounterHalf specR R else encCounterHalf specR R))) (if has1 then 5 else 4) Dir.right
raw_popLZeroF1
    (has1 : Bool) (L1 : List (TokL × ℕ)) (R : List (TokR × ℕ)) : multiStep target_tm ((0 >> 0 >> encCounterHalf specL L1) <{{5}} (1 >> 0 >> (if has1 then 1 >> 0 >> encCounterHalf specR R else encCounterHalf specR R))) (if has1 then 6 else 5) = some (evalListCounterCfg (popLZeroF1 has1 L1 R)) ∧ GLCFinalStepDir target_tm ((0 >> 0 >> encCounterHalf specL L1) <{{5}} (1 >> 0 >> (if has1 then 1 >> 0 >> encCounterHalf specR R else encCounterHalf specR R))) (if has1 then 6 else 5) Dir.right
step_E1_pow1110_has1
    (has1 : Bool) (m : ℕ) (l : tape) (R : List (TokR × ℕ)) : multiStep target_tm ((1 >> (([1110] ^ m) +> l)) <{{4}} (0 >> (if has1 then 1 >> 0 >> encCounterHalf specR R else encCounterHalf specR R))) (6 * m) = some ((1 >> l) <{{4}} (0 >> (if has1 then 1 >> 0 >> (([1010] ^ m) +> encCounterHalf specR R) else (([1010] ^ m) +> encCounterHalf specR R))))
step_mE1_sound
    (has1 : Bool) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hvL : validL L = true) (hvR : validR R = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepME1 has1 L R = some s') : validState s' = true ∧ ∃ k, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨mE1Mode has1, L, R⟩ s' k ∧ multiStep target_tm (evalListCounterCfg ⟨mE1Mode has1, L, R⟩) k = some (evalListCounterCfg s')
step_mF1_sound
    (has1 : Bool) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hvL : validL L = true) (hvR : validR R = true) {s' : GLCState ListCounterMode TokL TokR} (hs : stepMF1 has1 L R = some s') : validState s' = true ∧ ∃ k, StrictCounterProgress target_tm specL specR evalListCounterCfg modeIsRight modePfxL modePfxR ⟨mF1Mode has1, L, R⟩ s' k ∧ multiStep target_tm (evalListCounterCfg ⟨mF1Mode has1, L, R⟩) k = some (evalListCounterCfg s')
guarded_list_counter_step_sound
    ∀ s s', sys.validState s = true → sys.stepMacro s = some s' → sys.validState s' = true ∧ ∃ k_step, StrictCounterProgress target_tm sys.specL sys.specR evalListCounterCfg modeIsRight modePfxL modePfxR s s' k_step ∧ multiStep target_tm (evalListCounterCfg s) k_step = some (evalListCounterCfg s')
guarded_list_counter_halt_sound
    ∀ s, sys.validState s = true → sys.stepMacro s = none → ∃ k_halt cfg_h, k_halt ≤ 64 ∧ multiStep target_tm (evalListCounterCfg s) k_halt = some cfg_h ∧ (step target_tm cfg_h).isNone
orbit_sw_witness
    ∃ n_sw s_sw s_sw' k_sw, n_sw ≤ 2048 ∧ iterGuardedMacro sys.stepMacro n_sw sys.start = some s_sw ∧ sys.stepMacro s_sw = some s_sw' ∧ 12 ≤ k_sw ∧ multiStep target_tm (evalListCounterCfg s_sw) k_sw = some (evalListCounterCfg s_sw') ∧ ((ConsumesTopCounter sys.specL s_sw.L s_sw'.L ∧ 12 ≤ topRecordBitLen sys.specL s_sw.L) ∨ (ConsumesTopCounter sys.specR s_sw.R s_sw'.R ∧ 12 ≤ topRecordBitLen sys.specR s_sw.R))
parametric_sweep_family
    ∃ sf : ℕ → GLCState ListCounterMode TokL TokR, ∀ n : ℕ, sys.validState (sf n) = true ∧ ∃ s' k_fam, sys.stepMacro (sf n) = some s' ∧ n + 2 ≤ k_fam ∧ multiStep target_tm (evalListCounterCfg (sf n)) k_fam = some (evalListCounterCfg s') ∧ ((ConsumesTopCounter sys.specL (sf n).L s'.L ∧ n + 1 ≤ topRecordBitLen sys.specL (sf n).L) ∨ (ConsumesTopCounter sys.specR (sf n).R s'.R ∧ n + 1 ≤ topRecordBitLen sys.specR (sf n).R))
step_SEP_one_1010
    (l r : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, 1 >> 0 >> 1 >> 0 >> r⟩⟩ 4 = some ⟨some 0, ⟨0, 0 >> 1 >> 1 >> 1 >> 0 >> l, r⟩⟩
step_SEP_pow1010_local
    (m : ℕ) (l r : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, ([1010] ^ m) +> r⟩⟩ (4 * m) = some ⟨some 0, ⟨0, 0 >> (([1110] ^ m) +> l), r⟩⟩
step_E1_pow1110_grd
    (m : ℕ) (l r : tape) : multiStep target_tm ((1 >> (([1110] ^ m) +> l)) <{{4}} (0 >> r)) (6 * m) = some ((1 >> l) <{{4}} (0 >> (([1010] ^ m) +> r)))
raw_C_00
    (l r : tape) : multiStep target_tm ((1 >> l) {{2}}> (0 >> 0 >> r)) 2 = some ((1 >> 1 >> l) <{{4}} (0 >> r))
raw_C_01
    (l r : tape) : multiStep target_tm ((1 >> l) {{2}}> (0 >> 1 >> r)) 4 = some ⟨some 0, ⟨0, 0 >> l, 1 >> r⟩⟩
raw_C_10
    (l r : tape) : multiStep target_tm ((1 >> l) {{2}}> (1 >> 0 >> r)) 1 = some ⟨some 0, ⟨0, 0 >> 1 >> l, r⟩⟩
raw_C_11
    (l r : tape) : multiStep target_tm ((1 >> l) {{2}}> (1 >> 1 >> r)) 3 = some ((1 >> l) <{{4}} (0 >> 0 >> r))
raw_SEP_000
    (l r : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, 0 >> 0 >> 0 >> r⟩⟩ 4 = some ((1 >> 1 >> 1 >> 0 >> l) <{{4}} (0 >> r))
raw_SEP_001
    (l r : tape) : multiStep target_tm ⟨some 0, ⟨0, 0 >> l, 0 >> 0 >> 1 >> r⟩⟩ 6 = some ⟨some 0, ⟨0, 0 >> 1 >> 0 >> l, 1 >> r⟩⟩
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 1 E> 1` | 3 | 1 of 3 cells wrong, 8,916,581 times | `raw_E1_100_halt`, `guarded_list_counter_halt_sound` |
| `0 0 1 F> 0` | 3 | 1 of 3 cells wrong, 2,180 times | `raw_F1_100_halt`, `guarded_list_counter_halt_sound` |
| `0 0 1 0 A> 0 1 0 0 0` | 14 | 1 of 8 cells wrong, 1,781,125 times | `guarded_list_counter_halt_sound` |
| `0 0 1 1 1 1 1 F> 0 1` | 17 | 1 of 8 cells wrong, 12 times | `guarded_list_counter_halt_sound` |
| `0 0 1 0 A> 0 1 0 1 0 0 0 0` | 20 | 1 of 11 cells wrong, 1,361 times; always the cell 3 to the left | `guarded_list_counter_halt_sound` |
| `0 0 1 1 1 1 1 E> 1 0 0 0 0` | 25 | 2 of 11 cells wrong, 1,614,065 times | `guarded_list_counter_halt_sound` |
| `0 0 1 1 1 1 1 E> 1 0 1 0 0 0` | 29 | 2 of 12 cells wrong, 171,068 times | `guarded_list_counter_halt_sound` |
| `0 0 1 0 0 0 A> 0 0 0 0 0 0 1 0 0 0` | 42 | 2 of 15 cells wrong, once | `guarded_list_counter_halt_sound` |

20 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `one_sided_word_stack_halt_sound`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: Chaotic texture or irregular lists on both sides.
- Tracker: simulated to: 1.6e13 steps

## Used here

- DeepMind's map ran here for 503,316,479 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.4 steps (trusted).
