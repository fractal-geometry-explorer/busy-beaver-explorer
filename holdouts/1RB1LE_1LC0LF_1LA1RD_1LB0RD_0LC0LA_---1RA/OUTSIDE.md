# What others know about 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_HHH1RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_HHH1RA.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^37.6 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepStack`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> #### Frame Hygiene (`GuardedMergedFrames`, `NoAdjStride0`, `NoTripleCommute`, `NoAdjNonPrimRawNonComm`, `No3DistinctNonPrimGe2`, `GuardedAnchoredFrames`)

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 2 longer or further statements are only in the file.

```text
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
reach_A0_one
    (L R : tape) : ((mkCfgLB 0 0 L (1 >> R)) [target_tm]⊢^{3} mkCfgLB 0 0 (1 >> L) R)
reach_A0_ones
    ∀ (k : ℕ) (L R : tape), (mkCfgLB 0 0 L (onesBits k +> R)) [target_tm]⊢^{3 * k} mkCfgLB 0 0 (onesBits k +> L) R
reach_A0_empty
    (L R : tape) : ((mkCfgLB 0 0 L (0 >> R)) [target_tm]⊢^{3} (1 >> L) {{3}}> (1 >> R))
reach_A0_wr0
    (L R : tape) : ((mkCfgLB 0 0 L (1 >> (0 >> R))) [target_tm]⊢^{6} (1 >> (1 >> L)) {{3}}> (1 >> R))
reach_A0_wr2_to_A1
    (L R : tape) : ((mkCfgLB 0 0 L ([1010] +> R)) [target_tm]⊢^{11} mkCfgLB 0 1 (1 >> L) ([111] +> R))
reach_D1_ones
    ∀ (k : ℕ) (L R : tape), (mkCfgLB 3 1 L (onesBits k +> R)) [target_tm]⊢^{k} mkCfgLB 3 1 (zerosBits k +> L) R
reach_D1_frame
    (k : ℕ) (L R : tape) : (L {{3}}> (onesBits (k + 1) +> R)) [target_tm]⊢^{k + 1} (zerosBits (k + 1) +> L) {{3}}> R
reach_A1_11_one
    (L R : tape) : ((mkCfgLB 0 1 (1 >> (1 >> L)) R) [target_tm]⊢^{2} mkCfgLB 0 1 L (0 >> (1 >> R)))
reach_A1_11
    ∀ (p : ℕ) (L R : tape), (mkCfgLB 0 1 (onesBits (2 * p) +> L) R) [target_tm]⊢^{2 * p} mkCfgLB 0 1 L ([01] ^ p +> R)
reach_A1_WL_one
    (L R : tape) : ((mkCfgLB 0 1 ([0001] +> L) (0 >> R)) [target_tm]⊢^{16} mkCfgLB 0 1 L (0 >> (onesBits 4 +> R)))
reach_A1_WL
    ∀ (k : ℕ) (L R : tape), (mkCfgLB 0 1 ([0001] ^ k +> L) (0 >> R)) [target_tm]⊢^{16 * k} mkCfgLB 0 1 L (0 >> (onesBits (4 * k) +> R))
reach_bridge
    (L R : tape) : (mkCfgLB 0 0 ([1000] +> L) ([1010] +> R)) [target_tm]⊢^{16} mkCfgLB 0 0 L ([10101111] +> R)
reach_entry_prefix
    (L R : tape) : (mkCfgLB 0 0 ([0000] +> L) ([1010] +> R)) [target_tm]⊢^{16} mkCfgLB 3 1 ([1000] +> L) ([1111] +> R)
reach_entry
    (a : ℕ) (L R : tape) : (mkCfgLB 0 0 (zerosBits 4 +> L) ((wrBits 2 ++ blkBits a) +> R)) [target_tm]⊢^{4 * a + 22} mkCfgLB 3 0 ((zerosBits (4 * a + 6) ++ [1000]) +> L) R
reach_fwd_d0_blk
    (x : ℕ) (L R : tape) : (mkCfgLB 3 0 (zerosBits 3 +> L) (blkBits x +> R)) [target_tm]⊢^{12 * x + 18} mkCfgLB 3 1 (onesBits (4 * x + 5) +> L) R
reach_d1_ret_gen
    (m : ℕ) (L R : tape) : (mkCfgLB 3 1 ((onesBits (2 * m + 1) ++ zerosBits 3) +> L) ([10] +> R)) [target_tm]⊢^{2 * m + 8} mkCfgLB 0 0 L ((wrBits (m + 1) ++ onesBits 4) +> R)
reach_d1_ret0
    (x : ℕ) (L R : tape) : (mkCfgLB 3 1 ((onesBits (4 * x + 5) ++ zerosBits 3) +> L) (blkBits 0 +> R)) [target_tm]⊢^{4 * x + 12} mkCfgLB 0 0 L ((wrBits (2 * x + 3) ++ onesBits 4) +> R)
reach_Q
    ∀ (k : ℕ) (L R : tape), (mkCfgLB 0 0 (zerosBits (4 * k) +> L) (wrBits (2 * k + 3) +> R)) [target_tm]⊢^{88 * (2 ^ k - 1) - 20 * k} mkCfgLB 0 0 L ((wrBits 2 ++ blkBits k ++ onesBits (4 * k)) +> R)
reach_exit_A1z_WR
    (k : ℕ) (R : tape) : ((mkCfgLB 0 1 default (0 >> (wrBits (2 * k + 2) +> R))) [target_tm]⊢^{88 * 2 ^ k - 4 * k - 44} (0 >> (onesBits (4 * k + 5) +> (zerosBits (4 * k + 3) +> (1 >> blank)))) {{3}}> R)
reach_D0_halt
    (L R : tape) : (mkCfgLB 3 0 (1 >> (0 >> L)) R) [target_tm]⊢^{2} mkCfgLB 5 0 L (0 >> (1 >> R))
reach_D0_O_ge2
    (L R : tape) : ((mkCfgLB 3 0 (1 >> (1 >> L)) R) [target_tm]⊢^{6} mkCfgLB 0 0 (1 >> (1 >> L)) R)
reach_D0_01
    (L R : tape) : ((mkCfgLB 3 0 (0 >> (1 >> L)) R) [target_tm]⊢^{5} (0 >> (0 >> (1 >> L))) {{3}}> R)
reach_D0_001
    (L R : tape) : ((mkCfgLB 3 0 (0 >> (0 >> (1 >> L))) R) [target_tm]⊢^{3} mkCfgLB 0 1 L ([111] +> R))
reach_D0_000
    (L R : tape) : ((mkCfgLB 3 0 (0 >> (0 >> (0 >> L))) R) [target_tm]⊢^{12} mkCfgLB 0 0 ([111] +> L) R)
reach_A1_000
    (L R : tape) : ((mkCfgLB 0 1 (0 >> (0 >> (0 >> L))) R) [target_tm]⊢^{9} (1 >> (1 >> L)) {{3}}> (1 >> (1 >> R)))
reach_A1_001
    (L R : tape) : ((mkCfgLB 0 1 (0 >> (0 >> (1 >> L))) R) [target_tm]⊢^{3} mkCfgLB 0 1 L (1 >> (0 >> (1 >> R))))
reach_A1_01
    (L R : tape) : (mkCfgLB 0 1 (0 >> (1 >> L)) R) [target_tm]⊢^{3} mkCfgLB 3 0 (1 >> L) (1 >> R)
reach_A1_10
    (L R : tape) : ((mkCfgLB 0 1 (1 >> (0 >> L)) R) [target_tm]⊢^{5} (1 >> L) {{3}}> (1 >> (1 >> R)))
reach_D1_wr1_10
    (L R : tape) : (mkCfgLB 3 1 (1 >> L) ([010] +> R)) [target_tm]⊢^{10} mkCfgLB 0 0 (1 >> L) (onesBits 3 +> R)
finishD0Step_sound
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) (hvL : validL L) (hvR : validR R) (s' : GuardedStackState StackMode TokL TokR) (hstep : finishD0Step L R = some s') : evalOneSidedValid guardSpec s' = true ∧ ∃ n, 1 ≤ n ∧ ((mkCfgLB 3 0 (encGuardedHalf specL L) (encGuardedHalf specR R)) [target_tm]⊢^{n} evalStackCfg s')
step_none_halts_aux
    (s : GuardedStackState StackMode TokL TokR) (hv : evalOneSidedValid guardSpec s = true) (hnone : stepStack s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 1 D> 0` | 2 | 1 of 2 cells wrong, 13,636,365 times | `step_none_halts_aux` |
| `0 1 0 A> 1` | 5 | 1 of 3 cells wrong, 13,636,238 times | `step_none_halts_aux` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "The odd token at the right end does no harm": already in our reduction. Their shapes are the last 2 to 5 steps before a halt, and our token models already give the exact halting conditions.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Tracker: simulated to: 1e224 steps

## Used here

- DeepMind's map ran here for 35,651,583 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.6 steps (trusted).
- DeepMind states a deeper reach (10^37.6).
