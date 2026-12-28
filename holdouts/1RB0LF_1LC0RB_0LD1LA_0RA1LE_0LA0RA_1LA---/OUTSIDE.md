# What others know about 1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Decided in busycoq** (Rocq, added to its BB6 branch by the maintainer, commit 9400a31): nonhalting. File: `verify/FIBv8.v`. Compiled here on 28 December 2026; see `README.md`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LAHHH.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^5,029 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---`,
> a 3-mode (`BR_n_n`, `AL_n_n`, `DL_n_0`) asymmetric `(3, 2)`-separator pair-stack
> (`dSym = 1, sSym = 0`) combining composite inner-loop mod-3 sweeps with 40 kernel-checked
> rule families over balanced binary lookup trees. Mirrored conjugate of
> `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 36 longer or further statements are only in the file.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
init_reaches_validStack48
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ ValidStack48 cfg₀
step_A1
    (L U R : List (ℕ × ℕ)) : (ModeA L ((0, 0) :: U) R) [target_tm]⊢⁺ (ModeA L U ((0, 0) :: R))
step_A2
    (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U R : List (ℕ × ℕ)) : (ModeA L ((0, 1) :: (d2, z2) :: U) R) [target_tm]⊢⁺ (ModeB L ((d2 + 1, z2) :: U) ((0, 0) :: R))
step_A3
    (L : List (ℕ × ℕ)) (z : ℕ) (U R : List (ℕ × ℕ)) : (ModeA L ((0, z + 2) :: U) R) [target_tm]⊢⁺ (ModeB L ((0, z) :: U) ((0, 0) :: R))
step_B1
    (L U R : List (ℕ × ℕ)) : (ModeB L U ((0, 1) :: R)) [target_tm]⊢⁺ (ModeD L U ((0, 0) :: R))
step_B2
    (L U : List (ℕ × ℕ)) : (ModeB L U [(0, 0)]) [target_tm]⊢⁺ (ModeD L U [(0, 0)])
step_B3
    (L U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeB L U ((0, 0) :: (dr, br) :: R)) [target_tm]⊢⁺ (ModeD L U ((dr + 1, br) :: R))
shift_B_ones
    (k : ℕ) (L R : tape) : (L {{B}}> (([1] ^ k) +> R)) [target_tm]⊢* ((([0] ^ k) +> L) {{B}}> R)
step_B4
    (L U : List (ℕ × ℕ)) (d : ℕ) (R : List (ℕ × ℕ)) : (ModeB L U ((d + 1, 1) :: R)) [target_tm]⊢⁺ (ModeB L ((0, d) :: U) ((0, 0) :: R))
step_B5
    (L U : List (ℕ × ℕ)) (d : ℕ) : (ModeB L U [(d + 1, 0)]) [target_tm]⊢⁺ (ModeB L ((0, d) :: U) [(0, 0)])
step_B6
    (L U : List (ℕ × ℕ)) (d dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeB L U ((d + 1, 0) :: (dr, br) :: R)) [target_tm]⊢⁺ (ModeB L ((0, d) :: U) ((dr + 1, br) :: R))
step_D1
    (L : List (ℕ × ℕ)) (d z : ℕ) (U R : List (ℕ × ℕ)) : (ModeD L ((d + 2, z) :: U) R) [target_tm]⊢⁺ (ModeA L ((d, z) :: U) ((0, 1) :: R))
step_D2
    (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U R : List (ℕ × ℕ)) : (ModeD L ((1, 0) :: (d2, z2) :: U) R) [target_tm]⊢⁺ (ModeB L ((d2 + 1, z2) :: U) ((0, 1) :: R))
step_D3
    (L : List (ℕ × ℕ)) (z : ℕ) (U R : List (ℕ × ℕ)) : (ModeD L ((1, z + 1) :: U) R) [target_tm]⊢⁺ (ModeB L ((0, z) :: U) ((0, 1) :: R))
step_D5
    (L U R : List (ℕ × ℕ)) : (ModeD L ((0, 1) :: U) R) [target_tm]⊢⁺ (ModeA L U ((2, 0) :: R))
step_D6
    (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U R : List (ℕ × ℕ)) : (ModeD L ((0, 2) :: (d2, z2) :: U) R) [target_tm]⊢⁺ (ModeB L ((d2 + 1, z2) :: U) ((2, 0) :: R))
step_D7
    (L : List (ℕ × ℕ)) (z : ℕ) (U R : List (ℕ × ℕ)) : (ModeD L ((0, z + 3) :: U) R) [target_tm]⊢⁺ (ModeB L ((0, z) :: U) ((2, 0) :: R))
step_D_0_0_z0
    (L U R : List (ℕ × ℕ)) : (ModeD L ((0, 0) :: (0, 0) :: U) R) [target_tm]⊢⁺ (ModeA L U ((0, 1) :: (0, 0) :: R))
step_D_0_0_z1
    (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U R : List (ℕ × ℕ)) : (ModeD L ((0, 0) :: (0, 1) :: (d3, z3) :: U) R) [target_tm]⊢⁺ (ModeB L ((d3 + 1, z3) :: U) ((0, 1) :: (0, 0) :: R))
step_D_0_0_zge2
    (L : List (ℕ × ℕ)) (z2 : ℕ) (U R : List (ℕ × ℕ)) : (ModeD L ((0, 0) :: (0, z2 + 2) :: U) R) [target_tm]⊢⁺ (ModeB L ((0, z2) :: U) ((0, 1) :: (0, 0) :: R))
step_B4B2
    (L U : List (ℕ × ℕ)) (d : ℕ) : (ModeB L U [(d + 1, 1)]) [target_tm]⊢⁺ (ModeD L ((0, d) :: U) [(0, 0)])
step_B4B3
    (L U : List (ℕ × ℕ)) (d dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeB L U ((d + 1, 1) :: (dr, br) :: R)) [target_tm]⊢⁺ (ModeD L ((0, d) :: U) ((dr + 1, br) :: R))
step_B5B2
    (L U : List (ℕ × ℕ)) (d : ℕ) : (ModeB L U [(d + 1, 0)]) [target_tm]⊢⁺ (ModeD L ((0, d) :: U) [(0, 0)])
step_A2B3
    (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeA L ((0, 1) :: (d2, z2) :: U) ((dr, br) :: R)) [target_tm]⊢⁺ (ModeD L ((d2 + 1, z2) :: U) ((dr + 1, br) :: R))
step_A3B3
    (L : List (ℕ × ℕ)) (z : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeA L ((0, z + 2) :: U) ((dr, br) :: R)) [target_tm]⊢⁺ (ModeD L ((0, z) :: U) ((dr + 1, br) :: R))
step_D2B1
    (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U R : List (ℕ × ℕ)) : (ModeD L ((1, 0) :: (d2, z2) :: U) R) [target_tm]⊢⁺ (ModeD L ((d2 + 1, z2) :: U) ((0, 0) :: R))
step_D3B1
    (L : List (ℕ × ℕ)) (z : ℕ) (U R : List (ℕ × ℕ)) : (ModeD L ((1, z + 1) :: U) R) [target_tm]⊢⁺ (ModeD L ((0, z) :: U) ((0, 0) :: R))
step_D_0_0_z1_B1
    (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U R : List (ℕ × ℕ)) : (ModeD L ((0, 0) :: (0, 1) :: (d3, z3) :: U) R) [target_tm]⊢⁺ (ModeD L ((d3 + 1, z3) :: U) ((0, 0) :: (0, 0) :: R))
step_D_0_0_zge2_B1
    (L : List (ℕ × ℕ)) (z2 : ℕ) (U R : List (ℕ × ℕ)) : (ModeD L ((0, 0) :: (0, z2 + 2) :: U) R) [target_tm]⊢⁺ (ModeD L ((0, z2) :: U) ((0, 0) :: (0, 0) :: R))
step_D6B6
    (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeD L ((0, 2) :: (d2, z2) :: U) ((dr, br) :: R)) [target_tm]⊢⁺ (ModeB L ((0, 1) :: (d2 + 1, z2) :: U) ((dr + 1, br) :: R))
step_D7B6
    (L : List (ℕ × ℕ)) (z : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeD L ((0, z + 3) :: U) ((dr, br) :: R)) [target_tm]⊢⁺ (ModeB L ((0, 1) :: (0, z) :: U) ((dr + 1, br) :: R))
step_B4B3_1_D5
    (L U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeB L U ((2, 1) :: (dr, br) :: R)) [target_tm]⊢⁺ (ModeA L U ((2, 0) :: (dr + 1, br) :: R))
step_B4B3_2_D6B6
    (L : List (ℕ × ℕ)) (du zu : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeB L ((du, zu) :: U) ((3, 1) :: (dr, br) :: R)) [target_tm]⊢⁺ (ModeB L ((0, 1) :: (du + 1, zu) :: U) ((dr + 2, br) :: R))
step_A3B3_1_D5
    (L U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeA L ((0, 3) :: U) ((dr, br) :: R)) [target_tm]⊢⁺ (ModeA L U ((2, 0) :: (dr + 1, br) :: R))
step_A3B3_2_D6B6
    (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeA L ((0, 4) :: (d2, z2) :: U) ((dr, br) :: R)) [target_tm]⊢⁺ (ModeB L ((0, 1) :: (d2 + 1, z2) :: U) ((dr + 2, br) :: R))
step_D5_M4
    (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeD L ((0, 1) :: (0, 4) :: (d3, z3) :: U) ((dr, br) :: R)) [target_tm]⊢⁺ (ModeB L ((0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) ((dr + 1, br) :: R))
step_B4B3_1_M5
    (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeB L ((0, 4) :: (d2, z2) :: U) ((2, 1) :: (dr, br) :: R)) [target_tm]⊢⁺ (ModeB L ((0, 3) :: (0, 1) :: (d2 + 1, z2) :: U) ((dr + 2, br) :: R))
step_A3B3_1_M5
    (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeA L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((dr, br) :: R)) [target_tm]⊢⁺ (ModeB L ((0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) ((dr + 2, br) :: R))
step_A3B3_1_M6
    (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr2 br2 : ℕ) (R : List (ℕ × ℕ)) : (ModeA L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((2, 0) :: (dr2, br2) :: R)) [target_tm]⊢⁺ (ModeB L ((0, 3) :: (0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) ((dr2 + 1, br2) :: R))
step_A2B3_D1
    (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeA L ((0, 1) :: (d2 + 1, z2) :: U) ((dr, br) :: R)) [target_tm]⊢⁺ (ModeA L ((d2, z2) :: U) ((0, 1) :: (dr + 1, br) :: R))
step_A3B3_2_M6
    (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U : List (ℕ × ℕ)) (dr2 br2 : ℕ) (R : List (ℕ × ℕ)) : (ModeA L ((0, 4) :: (d2, z2) :: U) ((0, 1) :: (dr2, br2) :: R)) [target_tm]⊢⁺ (ModeA L ((d2, z2) :: U) ((0, 1) :: (3, 0) :: (dr2 + 1, br2) :: R))
step_A3B3_1_M11
    (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr2 br2 : ℕ) (R : List (ℕ × ℕ)) : (ModeA L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((0, 1) :: (dr2, br2) :: R)) [target_tm]⊢⁺ (ModeA L ((d3, z3) :: U) ((0, 1) :: (3, 0) :: (3, 0) :: (dr2 + 1, br2) :: R))
step_A3B3_1_M14
    (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr3 br3 : ℕ) (R : List (ℕ × ℕ)) : (ModeA L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((2, 0) :: (1, 1) :: (dr3, br3) :: R)) [target_tm]⊢⁺ (ModeA L ((d3, z3) :: U) ((0, 1) :: (3, 0) :: (3, 0) :: (3, 0) :: (dr3 + 1, br3) :: R))
step_A3B3_1_M7
    (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr3 br3 : ℕ) (R : List (ℕ × ℕ)) : (ModeA L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((2, 0) :: (3, 0) :: (dr3, br3) :: R)) [target_tm]⊢⁺ (ModeB L ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) ((dr3 + 1, br3) :: R))
step_A3B3_1_M18
    (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr4 br4 : ℕ) (R : List (ℕ × ℕ)) : (ModeA L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((2, 0) :: (3, 0) :: (1, 1) :: (dr4, br4) :: R)) [target_tm]⊢⁺ (ModeA L ((d3, z3) :: U) ((0, 1) :: (3, 0) :: (3, 0) :: (3, 0) :: (3, 0) :: (dr4 + 1, br4) :: R))
step_B4B3_1_03_M4
    (L U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeB L ((0, 3) :: U) ((2, 1) :: (dr, br) :: R)) [target_tm]⊢⁺ (ModeA L U ((2, 0) :: (3, 0) :: (dr + 1, br) :: R))
step_B4B3_1_03_M8
    (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeB L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((2, 1) :: (dr, br) :: R)) [target_tm]⊢⁺ (ModeB L ((0, 3) :: (0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) ((dr + 2, br) :: R))
step_B4B3_1_03_03_D5
    (L U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeB L ((0, 3) :: (0, 3) :: U) ((2, 1) :: (dr, br) :: R)) [target_tm]⊢⁺ (ModeA L U ((2, 0) :: (3, 0) :: (3, 0) :: (dr + 1, br) :: R))
step_B4B3_1_03_03_M11
    (L : List (ℕ × ℕ)) (d4 z4 : ℕ) (U : List (ℕ × ℕ)) (dr br : ℕ) (R : List (ℕ × ℕ)) : (ModeB L ((0, 3) :: (0, 3) :: (0, 4) :: (d4, z4) :: U) ((2, 1) :: (dr, br) :: R)) [target_tm]⊢⁺ (ModeB L ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (d4 + 1, z4) :: U) ((dr + 2, br) :: R))
step_B4B3_1_03_03_M22
    (L : List (ℕ × ℕ)) (d4 z4 : ℕ) (U : List (ℕ × ℕ)) (dr2 br2 : ℕ) (R : List (ℕ × ℕ)) : (ModeB L ((0, 3) :: (0, 3) :: (0, 4) :: (d4, z4) :: U) ((2, 1) :: (0, 1) :: (dr2, br2) :: R)) [target_tm]⊢⁺ (ModeA L ((d4, z4) :: U) ((0, 1) :: (3, 0) :: (3, 0) :: (3, 0) :: (3, 0) :: (dr2 + 1, br2) :: R))
step_B6_3_11_M4
    (L U : List (ℕ × ℕ)) (dr2 br2 : ℕ) (R : List (ℕ × ℕ)) : (ModeB L U ((4, 0) :: (1, 1) :: (dr2, br2) :: R)) [target_tm]⊢⁺ (ModeA L U ((2, 0) :: (3, 0) :: (dr2 + 1, br2) :: R))
step_B6_3_11_M8
    (L : List (ℕ × ℕ)) (d2 z2 : ℕ) (U : List (ℕ × ℕ)) (dr2 br2 : ℕ) (R : List (ℕ × ℕ)) : (ModeB L ((0, 4) :: (d2, z2) :: U) ((4, 0) :: (1, 1) :: (dr2, br2) :: R)) [target_tm]⊢⁺ (ModeB L ((0, 3) :: (0, 3) :: (0, 1) :: (d2 + 1, z2) :: U) ((dr2 + 2, br2) :: R))
step_B6_3_11_03_D5
    (L U : List (ℕ × ℕ)) (dr2 br2 : ℕ) (R : List (ℕ × ℕ)) : (ModeB L ((0, 3) :: U) ((4, 0) :: (1, 1) :: (dr2, br2) :: R)) [target_tm]⊢⁺ (ModeA L U ((2, 0) :: (3, 0) :: (3, 0) :: (dr2 + 1, br2) :: R))
step_B6_3_11_03_M11
    (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr2 br2 : ℕ) (R : List (ℕ × ℕ)) : (ModeB L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((4, 0) :: (1, 1) :: (dr2, br2) :: R)) [target_tm]⊢⁺ (ModeB L ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (d3 + 1, z3) :: U) ((dr2 + 2, br2) :: R))
step_B6_3_11_03_M22
    (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr3 br3 : ℕ) (R : List (ℕ × ℕ)) : (ModeB L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((4, 0) :: (1, 1) :: (0, 1) :: (dr3, br3) :: R)) [target_tm]⊢⁺ (ModeA L ((d3, z3) :: U) ((0, 1) :: (3, 0) :: (3, 0) :: (3, 0) :: (3, 0) :: (dr3 + 1, br3) :: R))
step_B6_3_11_03_03_M6
    (L U : List (ℕ × ℕ)) (dr2 br2 : ℕ) (R : List (ℕ × ℕ)) : (ModeB L ((0, 3) :: (0, 3) :: U) ((4, 0) :: (1, 1) :: (dr2, br2) :: R)) [target_tm]⊢⁺ (ModeA L U ((2, 0) :: (3, 0) :: (3, 0) :: (3, 0) :: (dr2 + 1, br2) :: R))
step_B6_3_11_03_03_M12
    (L : List (ℕ × ℕ)) (d4 z4 : ℕ) (U : List (ℕ × ℕ)) (dr2 br2 : ℕ) (R : List (ℕ × ℕ)) : (ModeB L ((0, 3) :: (0, 3) :: (0, 4) :: (d4, z4) :: U) ((4, 0) :: (1, 1) :: (dr2, br2) :: R)) [target_tm]⊢⁺ (ModeB L ((0, 3) :: (0, 3) :: (0, 3) :: (0, 1) :: (d4 + 1, z4) :: U) ((4, 0) :: (dr2 + 1, br2) :: R))
step_A3B3_1_M22
    (L : List (ℕ × ℕ)) (d3 z3 : ℕ) (U : List (ℕ × ℕ)) (dr5 br5 : ℕ) (R : List (ℕ × ℕ)) : (ModeA L ((0, 3) :: (0, 4) :: (d3, z3) :: U) ((2, 0) :: (3, 0) :: (3, 0) :: (1, 1) :: (dr5, br5) :: R)) [target_tm]⊢⁺ (ModeA L ((d3, z3) :: U) ((0, 1) :: (3, 0) :: (3, 0) :: (3, 0) :: (3, 0) :: (3, 0) :: (dr5 + 1, br5) :: R))
step_D3B1_1_D5
    (L U R : List (ℕ × ℕ)) : (ModeD L ((1, 2) :: U) R) [target_tm]⊢⁺ (ModeA L U ((2, 0) :: (0, 0) :: R))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `1 A> 1` | 1 | 1 of 1 cells wrong, 28,620,523 times | `mode_AL_ge1_halts`, `counterexample_validStack_AL_ge1_halts` |
| `1 1 1 B> 0` | 3 | 1 of 3 cells wrong, 11,806,904 times | `counterexample_validStack_BR_ge2_nil_halts` |
| `1 1 0 D> 1` | 3 | 1 of 3 cells wrong, 12,280 times | `mode_DL_zero_sep0_ge1_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Chaotic Fractal Type 1.
- Newer tracker: A Bell with several counters, growing by about 3/2 or by irregular doubling.
- Tracker: simulated to: 4.6e79 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^90,539 steps (trusted).
