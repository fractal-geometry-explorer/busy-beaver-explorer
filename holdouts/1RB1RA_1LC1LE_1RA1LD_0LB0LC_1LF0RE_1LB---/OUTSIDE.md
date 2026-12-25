# What others know about 1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LBHHH.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LBHHH.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^75.2 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepStack`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Standalone, self-contained kernel-verified `HasOneSidedWordStackReduction target_tm`
> with ZERO dependency on `PriorGuarded` or extra options:
> - **5 nullary control modes (`StackMode`, `5 ≤ 6`):** `mAR`, `mCL`, `mCL3`, `mER`, `mFL`.
> - **1 cushion on `mCL3` (`[1, 1, 1]` on the dense side, `0` on all other modes).**
> - **Dense word-stack alphabet (`3 ≤ 5`):** `L0 = [0]`, `L1 = [1]`, `LW = [0, 0, 0, 1]` (designated).
> - **Nowhere-dense word-stack alphabet (`2 ≤ 5`, `NoFactor [0, 0, 1]`):** `R1 = [1]`, `R10 = [1, 0]` (designated).
> - **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47`):** sliding-window, head, and tail checks.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 39 longer or further statements are only in the file.

```text
tm_asweep_init34_c0
    (D N : tape) : (((1 >> 0 >> D) {{0}}> (1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> N)) [target_tm]⊢^{8} ((1 >> 1 >> 0 >> D) <{{2}} (1 >> 1 >> 1 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> N)))
tm_asweep_init34_c1
    (D N : tape) : (((1 >> 1 >> 0 >> D) <{{2}} (1 >> 1 >> 1 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> N)) [target_tm]⊢^{8} ((0 >> 0 >> 0 >> 1 >> D) {{4}}> (1 >> 1 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> N)))
tm_asweep_init34_c2
    (D N : tape) : (((0 >> 0 >> 0 >> 1 >> D) {{4}}> (1 >> 1 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> N)) [target_tm]⊢^{8} ((1 >> 1 >> 0 >> 0 >> 0 >> 1 >> D) {{0}}> (1 >> 1 >> 1 >> 0 >> 1 >> 0 >> 1 >> N)))
tm_asweep_init34_c3
    (D N : tape) : (((1 >> 1 >> 0 >> 0 >> 0 >> 1 >> D) {{0}}> (1 >> 1 >> 1 >> 0 >> 1 >> 0 >> 1 >> N)) [target_tm]⊢^{8} ((0 >> 0 >> 1 >> 1 >> 1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 1 >> D) <{{5}} (1 >> 1 >> N)))
tm_asweep_init34_c4
    (D N : tape) : (((0 >> 0 >> 1 >> 1 >> 1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 1 >> D) <{{5}} (1 >> 1 >> N)) [target_tm]⊢^{2} ((1 >> 1 >> 1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 1 >> D) <{{2}} (1 >> 1 >> 1 >> 1 >> N)))
tm_asweep_init34
    (D N : tape) : (((1 >> 0 >> D) {{0}}> (1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> N)) [target_tm]⊢^{34} ((1 >> 1 >> 1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 1 >> D) <{{2}} (1 >> 1 >> 1 >> 1 >> N)))
tm_init_blank
    ((blank {{0}}> blank) [target_tm]⊢^{2} ((1 >> blank) <{{2}} (1 >> blank)))
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
mstep_0
    (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c
sweep_AR_1
    (k : ℕ) (D N : tape) : ((D) {{0}}> ((([1] ^ k) +> N))) [target_tm]⊢^{k} (((([1] ^ k) +> D)) {{0}}> (N))
sweep_ER_1
    (k : ℕ) (D N : tape) : ((D) {{4}}> ((([1] ^ k) +> N))) [target_tm]⊢^{k} (((([0] ^ k) +> D)) {{4}}> (N))
sweep_CL_11
    (k : ℕ) (D N : tape) : (((([11] ^ k) +> D)) <{{2}} (N)) [target_tm]⊢^{2 * k} ((D) <{{2}} ((([01] ^ k) +> N)))
sweep_DL_11
    (k : ℕ) (D N : tape) : (((([11] ^ k) +> D)) <{{3}} (N)) [target_tm]⊢^{2 * k} ((D) <{{3}} ((([10] ^ k) +> N)))
tm_mCL3_DW_c0
    (D N : tape) : (((1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 1 >> D) <{{2}} N) [target_tm]⊢^{8} ((1 >> 1 >> 1 >> 1 >> D) {{1}}> (1 >> 0 >> 1 >> N)))
tm_mCL3_DW_c1
    (D N : tape) : (((1 >> 1 >> 1 >> 1 >> D) {{1}}> (1 >> 0 >> 1 >> N)) [target_tm]⊢^{6} ((1 >> 1 >> 1 >> D) <{{2}} (1 >> 1 >> 1 >> 1 >> N)))
tm_mCL3_DW
    (D N : tape) : (((1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 1 >> D) <{{2}} N) [target_tm]⊢^{14} ((1 >> 1 >> 1 >> D) <{{2}} (1 >> 1 >> 1 >> 1 >> N)))
tm_asweep_b1_2
    (D N : tape) : (((1 >> 1 >> 1 >> 1 >> 1 >> D) <{{2}} N) [target_tm]⊢^{2} ((1 >> 1 >> 1 >> D) <{{2}} (0 >> 1 >> N)))
tm_asweep_b2_up4_c0
    (D N : tape) : (((1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 0 >> D) <{{2}} N) [target_tm]⊢^{8} ((1 >> 1 >> 1 >> 0 >> D) {{1}}> (1 >> 0 >> 1 >> N)))
tm_asweep_b2_up4_c1
    (D N : tape) : (((1 >> 1 >> 1 >> 0 >> D) {{1}}> (1 >> 0 >> 1 >> N)) [target_tm]⊢^{8} ((0 >> D) <{{2}} (0 >> 1 >> 1 >> 1 >> 1 >> 1 >> N)))
tm_asweep_b2_up4_c2
    (D N : tape) : (((0 >> D) <{{2}} (0 >> 1 >> 1 >> 1 >> 1 >> 1 >> N)) [target_tm]⊢^{3} ((1 >> 1 >> D) <{{4}} (1 >> 1 >> 1 >> 1 >> 1 >> N)))
tm_asweep_b2_up4
    (D N : tape) : (((1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 0 >> D) <{{2}} N) [target_tm]⊢^{19} ((1 >> 1 >> D) <{{4}} (1 >> 1 >> 1 >> 1 >> 1 >> N)))
tm_asweep_b2_up7_c0
    (D N : tape) : (((1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 0 >> 0 >> 0 >> 0 >> D) <{{2}} N) [target_tm]⊢^{8} ((1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 0 >> D) {{1}}> (1 >> 0 >> 1 >> N)))
tm_asweep_b2_up7_c1
    (D N : tape) : (((1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 0 >> D) {{1}}> (1 >> 0 >> 1 >> N)) [target_tm]⊢^{8} ((0 >> 0 >> 0 >> 0 >> D) <{{2}} (0 >> 1 >> 1 >> 1 >> 1 >> 1 >> N)))
tm_asweep_b2_up7_c2
    (D N : tape) : (((0 >> 0 >> 0 >> 0 >> D) <{{2}} (0 >> 1 >> 1 >> 1 >> 1 >> 1 >> N)) [target_tm]⊢^{3} ((1 >> 1 >> 0 >> 0 >> 0 >> D) <{{4}} (1 >> 1 >> 1 >> 1 >> 1 >> N)))
tm_asweep_b2_up7
    (D N : tape) : (((1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 0 >> 0 >> 0 >> 0 >> D) <{{2}} N) [target_tm]⊢^{19} ((1 >> 1 >> 0 >> 0 >> 0 >> D) <{{4}} (1 >> 1 >> 1 >> 1 >> 1 >> N)))
tm_asweep_b3_turn4
    (D N : tape) : (((0 >> 0 >> 0 >> D) {{4}}> (0 >> 1 >> N)) [target_tm]⊢^{4} ((1 >> D) {{0}}> (1 >> 1 >> 1 >> 1 >> N)))
tm_asweep_b4_end7
    (D N : tape) : ((D {{0}}> (0 >> 1 >> 0 >> 1 >> N)) [target_tm]⊢^{7} (D <{{2}} (1 >> 1 >> 1 >> 1 >> N)))
tm_asweep_dp38_c0
    (D N : tape) : (((1 >> 0 >> 0 >> 0 >> 0 >> D) <{{2}} (0 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> N)) [target_tm]⊢^{8} ((0 >> 1 >> 1 >> 0 >> D) {{4}}> (1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> N)))
tm_asweep_dp38_c1
    (D N : tape) : (((0 >> 1 >> 1 >> 0 >> D) {{4}}> (1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> N)) [target_tm]⊢^{8} ((1 >> 1 >> D) {{1}}> (1 >> 1 >> 1 >> 1 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> N)))
tm_asweep_dp38_c2
    (D N : tape) : (((1 >> 1 >> D) {{1}}> (1 >> 1 >> 1 >> 1 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> N)) [target_tm]⊢^{8} ((0 >> 0 >> 0 >> 0 >> 0 >> 0 >> 1 >> D) <{{5}} (1 >> 1 >> 0 >> 1 >> 0 >> 1 >> N)))
tm_asweep_dp38_c3
    (D N : tape) : (((0 >> 0 >> 0 >> 0 >> 0 >> 0 >> 1 >> D) <{{5}} (1 >> 1 >> 0 >> 1 >> 0 >> 1 >> N)) [target_tm]⊢^{8} ((1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 1 >> D) {{1}}> (1 >> 0 >> 1 >> N)))
tm_asweep_dp38_c4
    (D N : tape) : (((1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 1 >> D) {{1}}> (1 >> 0 >> 1 >> N)) [target_tm]⊢^{6} ((1 >> 1 >> 1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 1 >> D) <{{2}} (1 >> 1 >> 1 >> 1 >> N)))
tm_asweep_dp38
    (D N : tape) : (((1 >> 0 >> 0 >> 0 >> 0 >> D) <{{2}} (0 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> N)) [target_tm]⊢^{38} ((1 >> 1 >> 1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 1 >> D) <{{2}} (1 >> 1 >> 1 >> 1 >> N)))
tm_asweep_odd_1_c0
    (D N : tape) : (((1 >> 0 >> D) {{0}}> (1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> N)) [target_tm]⊢^{8} ((1 >> 1 >> 0 >> D) <{{2}} (1 >> 1 >> 1 >> 1 >> 0 >> 1 >> N)))
tm_asweep_odd_1_c1
    (D N : tape) : (((1 >> 1 >> 0 >> D) <{{2}} (1 >> 1 >> 1 >> 1 >> 0 >> 1 >> N)) [target_tm]⊢^{8} ((0 >> 0 >> 0 >> 1 >> D) {{4}}> (1 >> 1 >> 1 >> 0 >> 1 >> N)))
tm_asweep_odd_1_c2
    (D N : tape) : (((0 >> 0 >> 0 >> 1 >> D) {{4}}> (1 >> 1 >> 1 >> 0 >> 1 >> N)) [target_tm]⊢^{8} ((1 >> 1 >> 0 >> 0 >> 0 >> 1 >> D) {{0}}> (1 >> 1 >> 1 >> N)))
tm_asweep_odd_1_c3
    (D N : tape) : (((1 >> 1 >> 0 >> 0 >> 0 >> 1 >> D) {{0}}> (1 >> 1 >> 1 >> N)) [target_tm]⊢^{2} ((1 >> 1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 1 >> D) {{0}}> (1 >> N)))
tm_asweep_odd_1
    (D N : tape) : (((1 >> 0 >> D) {{0}}> (1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> N)) [target_tm]⊢^{26} ((1 >> 1 >> 1 >> 1 >> 0 >> 0 >> 0 >> 1 >> D) {{0}}> (1 >> N)))
tm_asweep_even_suf4
    (D N : tape) : ((D {{0}}> (1 >> 0 >> 1 >> N)) [target_tm]⊢^{4} ((0 >> 1 >> D) {{4}}> (1 >> N)))
sweep_CL3_W
    (k : ℕ) (D N : tape) : ((1 >> 1 >> 1 >> (([0001] ^ k) +> D)) <{{2}} (N)) [target_tm]⊢^{14 * k} ((1 >> 1 >> 1 >> D) <{{2}} ((([1] ^ (4 * k)) +> N)))
sweep_AR_10_up4
    (m : ℕ) (D N : tape) : ((([1] ^ 5 ++ [0001] ^ (m + 1) ++ [0] ^ 4) +> D) <{{2}} ((([1] ^ (4 * m)) +> N))) [target_tm]⊢^{52 + 22 * m} ((([1] ^ (4 * m + 4) ++ [0] ^ (4 * m + 7) ++ [1]) +> D) {{0}}> ((1 >> N)))
sweep_AR_10_up7
    (m : ℕ) (D N : tape) : ((([1] ^ 5 ++ [0001] ^ m ++ [0] ^ 7) +> D) <{{2}} (([1] ^ (4 * m) ++ [0101]) +> N)) [target_tm]⊢^{42 + 22 * m} ((([1] ^ (4 * m + 5) ++ [0] ^ (4 * m + 3) ++ [1000]) +> D) <{{2}} ((([1] ^ 4) +> N)))
sweep_AR_10_down_peel
    (k : ℕ) (hk : 2 ≤ k) (D N : tape) : ((([1] ^ (4 * k + 1) ++ [0] ^ (4 * k - 1) ++ [1]) +> D) <{{2}} (N)) [target_tm]⊢^{4 * k + 38} ((([1] ^ 5 ++ [0001] ++ [0] ^ (4 * k - 5) ++ [1]) +> D) <{{2}} (([1] ^ 4 ++ [01] ^ (2 * k - 4)) +> N))
down_inner_of_ih
    (M : ℕ) (h_col : ∀ m, 1 ≤ m → m ≤ M → ∀ D N : tape, ((([1] ^ (4 * m + 1) ++ [0] ^ (4 * m - 1) ++ [1]) +> D) <{{2}} (N)) [target_tm]⊢^{34 * 2 ^ m - 22 * m - 46} ((([1] ^ 5 ++ [0001] ^ m) +> D) <{{2}} ((([1] ^ (4 * (m - 1))) +> N)))) : ∀ s m, 1 ≤ s → 1 ≤ m → m + s ≤ M + 1 → ∀ D N : tape, ((([1] ^ 5 ++ [0001] ^ m ++ [0] ^ (4 * s + 3) ++ [1]) +> D) <{{2}} (([1] ^ (4 * m) ++ [01] ^ (2 * s)) +> N)) [target_tm]⊢^{34 * 2 ^ (m + s) - 34 * 2 ^ (m + 1) + 22 * m + 46 - 4 * s} ((([1] ^ (4 * (m + s) + 1) ++ [0] ^ (4 * (m + s) - 1) ++ [10001]) +> D) <{{2}} ((([1] ^ 4) +> N)))
sweep_AR_10_down_step
    (k : ℕ) (hk : 2 ≤ k) (D N : tape) : ((([1] ^ (4 * k + 1) ++ [0] ^ (4 * k - 1) ++ [1]) +> D) <{{2}} (N)) [target_tm]⊢^{34 * 2 ^ (k - 1) - 22} ((([1] ^ (4 * k - 3) ++ [0] ^ (4 * k - 5) ++ [10001]) +> D) <{{2}} ((([1] ^ 4) +> N)))
sweep_AR_10_down_collapse
    (m : ℕ) (hm : 1 ≤ m) (D N : tape) : ((([1] ^ (4 * m + 1) ++ [0] ^ (4 * m - 1) ++ [1]) +> D) <{{2}} (N)) [target_tm]⊢^{34 * 2 ^ m - 22 * m - 46} ((([1] ^ 5 ++ [0001] ^ m) +> D) <{{2}} ((([1] ^ (4 * (m - 1))) +> N)))
climb_inner
    (s m : ℕ) (hm : 1 ≤ m) (D N : tape) : ((([1] ^ 5 ++ [0001] ^ m ++ [0] ^ (4 * (s + 1))) +> D) <{{2}} (([1] ^ (4 * m) ++ [01] ^ (2 * s)) +> N)) [target_tm]⊢^{34 * 2 ^ (m + s + 1) - 34 * 2 ^ (m + 1) + 22 * m + 34 - 4 * s} ((([1] ^ (4 * (m + s + 1)) ++ [0] ^ (4 * (m + s + 1) - 1) ++ [1]) +> D) {{0}}> ((1 >> N)))
sweep_AR_10_odd
    (k : ℕ) (hk : 1 ≤ k) (D N : tape) : (((1 >> ([0] ^ (4 * k - 3) +> D))) {{0}}> (([10] ^ (2 * k + 1) +> (1 >> N)))) [target_tm]⊢^{34 * 2 ^ k - 4 * k - 38} ((([1] ^ (4 * k) ++ [0] ^ (4 * k - 1) ++ [1]) +> D) {{0}}> ((1 >> N)))
sweep_AR_10_even
    (k : ℕ) (hk : 1 ≤ k) (D N : tape) : (((1 >> ([0] ^ (4 * k - 3) +> D))) {{0}}> (([10] ^ (2 * k + 2) +> (1 >> N)))) [target_tm]⊢^{34 * 2 ^ k - 4 * k - 34} (((0 >> (([1] ^ (4 * k + 1) ++ [0] ^ (4 * k - 1) ++ [1]) +> D))) {{4}}> ((1 >> N)))
tm_mAR_10_empty
    (D : tape) : ((D {{0}}> (1 >> 0 >> blank)) [target_tm]⊢^{3} ((1 >> 1 >> D) <{{2}} (1 >> blank)))
tm_mAR_10_10
    (D N : tape) : ((D {{0}}> (1 >> 0 >> 1 >> 0 >> N)) [target_tm]⊢^{6} ((0 >> 0 >> 1 >> D) <{{5}} (1 >> N)))
tm_mER_N1_tail
    (D N : tape) : ((D {{4}}> (1 >> 0 >> N)) [target_tm]⊢^{2} ((0 >> D) <{{5}} (1 >> N)))
tm_mER_N10_emptyD
    (N : tape) : ((blank {{4}}> (1 >> 0 >> N)) [target_tm]⊢^{4} (blank <{{2}} (1 >> 1 >> 1 >> N)))
tm_mFL_empty
    (N : tape) : ((blank <{{5}} N) [target_tm]⊢^{3} ((1 >> blank) {{0}}> (1 >> 1 >> N)))
tm_mFL_DW
    (D N : tape) : (((0 >> 0 >> 0 >> 1 >> D) <{{5}} N) [target_tm]⊢^{3} ((1 >> 1 >> D) {{0}}> (1 >> 1 >> N)))
tm_mFL_D0_ge2
    (D N : tape) : (((0 >> 0 >> 0 >> D) <{{5}} N) [target_tm]⊢^{3} ((1 >> D) {{0}}> (1 >> 1 >> N)))
tm_mFL_D0_1
    (D N : tape) : (((0 >> 0 >> D) <{{5}} N) [target_tm]⊢^{2} (D <{{2}} (1 >> 1 >> N)))
tm_mFL_D0_0_DW
    (D N : tape) : (((0 >> 0 >> 0 >> 0 >> 1 >> D) <{{5}} N) [target_tm]⊢^{3} ((1 >> 0 >> 1 >> D) {{0}}> (1 >> 1 >> N)))
tm_mFL_D0_0_D1_ge1
    (D N : tape) : (((0 >> 1 >> 1 >> D) <{{5}} N) [target_tm]⊢^{3} ((0 >> D) {{4}}> (1 >> 1 >> N)))
tm_mFL_D0_0_D1_0_empty
    (N : tape) : (((0 >> 1 >> blank) <{{5}} N) [target_tm]⊢^{3} (blank <{{5}} (1 >> 1 >> 1 >> N)))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `F> 1` | 0 | never in this state on this cell | `one_sided_word_stack_halt_sound` |
| `1 E> 0` | 1 | 1 of 1 cells wrong, 17,647,058 times | `one_sided_word_stack_halt_sound` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: One table, four starts. An exact odometer on a list of tokens, proved in Rocq for all sizes. A halt needs about 4 parity walls at once and runs show at most 2, but that bound is not proved. No halt to about 1e203 steps.
- Tracker: simulated to: 1e230 steps

## Used here

- DeepMind's map ran here for 50,331,647 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^11.0 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^23 steps without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
- DeepMind states a deeper reach (10^75.2).
