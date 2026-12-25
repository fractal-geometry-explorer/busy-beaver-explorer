# What others know about 1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LA---_0RC1LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LAHHH_0RC1LA.lean](https://github.com/google-deepmind/cryptids/blob/3392f63/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LAHHH_0RC1LA.lean) (pull request 109, open at `3392f63`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepStack`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Standalone, self-contained kernel-verified `HasOneSidedWordStackReduction target_tm`:
> - **3 nullary control modes (`StackMode`, `3 ≤ 6`):** `mCR` (`q = 2`), `mAL` (`q = 0`), `mBL` (`q = 1`),
>   eliminating 3 raw TM states (`q ∈ {3, 4, 5}`, witness `q_elim = 3`).
> - **Zero cushions (`modePfxL = []`, `modePfxR = []`).**
> - **Nowhere-dense left word-stack alphabet (`3 ≤ 5`, `NoFactor [0, 0, 1]`):**
>   `L1 = [1]`, `L01 = [0, 1]`, `L011 = [0, 1, 1]` (designated).
> - **Dense right word-stack alphabet (`3 ≤ 5`):**
>   `R0 = [0]`, `R1 = [1]`, `R01 = [0, 1]` (designated).
> - **Trivial 1-state one-sided DFA (`ndDfaStates = 0 ≤ 47`):** purely local window/head/tail invariants.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 1 longer or further statements are only in the file.

```text
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
mstep_0
    (c : Cfg (Fin 2) (Fin 6)) : multiStep target_tm c 0 = some c
walk_mBL_L1
    (k : ℕ) (L R : tape) : (((([1] ^ k) +> L) <{{1}} R)) [target_tm]⊢^{k} (L <{{1}} (([0] ^ k) +> R))
walk_mAL_11
    (k : ℕ) (L R : tape) : (((([11] ^ k) +> L) <{{0}} R)) [target_tm]⊢^{2 * k} (L <{{0}} (([10] ^ k) +> R))
walk_mCR_10
    (k : ℕ) (L R : tape) : (L {{2}}> (([10] ^ k) +> R)) [target_tm]⊢^{2 * k} (((([11] ^ k) +> L) {{2}}> R))
tm_mBL_nil
    (R : tape) : ((blank <{{1}} R) [target_tm]⊢^{1} ((1 >> blank) {{2}}> R))
tm_mBL_0
    (L : tape) (R : tape) : (((0 >> L) <{{1}} R) [target_tm]⊢^{1} ((1 >> L) {{2}}> R))
tm_mAL_nil
    (R : tape) : ((blank <{{0}} (1 >> (0 >> R))) [target_tm]⊢^{3} (blank <{{1}} (0 >> (0 >> (0 >> R)))))
tm_mAL_odd_nil
    (R : tape) : (((1 >> blank) <{{0}} R) [target_tm]⊢^{2} (blank {{2}}> (0 >> R)))
tm_mAL_odd_0
    (L : tape) (R : tape) : (((1 >> (0 >> L)) <{{0}} R) [target_tm]⊢^{2} ((0 >> L) {{2}}> (0 >> R)))
tm_mAL_L01_0
    (L : tape) (R : tape) : (((0 >> (1 >> L)) <{{0}} (1 >> (0 >> R))) [target_tm]⊢^{3} ((1 >> L) <{{1}} (0 >> (0 >> (0 >> R)))))
tm_mAL_L01_succ
    (L : tape) (R : tape) : (((0 >> (1 >> (0 >> (1 >> L)))) <{{0}} (1 >> (0 >> R))) [target_tm]⊢^{5} ((1 >> (1 >> L)) {{2}}> (0 >> (0 >> (0 >> (0 >> R))))))
tm_mAL_L011_0
    (L : tape) (R : tape) : (((0 >> (1 >> (1 >> L))) <{{0}} (1 >> (0 >> R))) [target_tm]⊢^{3} ((1 >> (1 >> L)) <{{1}} (0 >> (0 >> (0 >> R)))))
tm_mAL_L011_succ
    (L : tape) (R : tape) : (((0 >> (1 >> (1 >> (0 >> (1 >> (1 >> L)))))) <{{0}} (1 >> (0 >> R))) [target_tm]⊢^{6} ((1 >> (1 >> (1 >> L))) {{2}}> (0 >> (0 >> (0 >> (0 >> (0 >> R)))))))
tm_mCR_nil
    (L : tape) : ((L {{2}}> blank) [target_tm]⊢^{5} (L <{{0}} (1 >> (0 >> (1 >> blank)))))
tm_mCR_010
    (L : tape) (R : tape) : ((L {{2}}> (0 >> (1 >> (0 >> R)))) [target_tm]⊢^{3} ((0 >> (1 >> (1 >> L))) {{2}}> R))
tm_mCR_011
    (L : tape) (R : tape) : ((L {{2}}> (0 >> (1 >> (1 >> R)))) [target_tm]⊢^{5} (L <{{0}} (1 >> (0 >> (1 >> R)))))
tm_mCR_10
    (L : tape) (R : tape) : ((L {{2}}> (1 >> (0 >> R))) [target_tm]⊢^{2} ((1 >> (1 >> L)) {{2}}> R))
tm_mCR_1_nil
    (L : tape) : ((L {{2}}> (1 >> blank)) [target_tm]⊢^{2} ((1 >> (1 >> L)) {{2}}> blank))
tm_mCR_11
    (L : tape) (R : tape) : ((L {{2}}> (1 >> (1 >> R))) [target_tm]⊢^{3} (L <{{1}} (0 >> (0 >> R))))
tm_mCR_11_exit_succ
    (L : tape) (R : tape) : ((L {{2}}> (1 >> (1 >> R))) [target_tm]⊢^{2} ((1 >> L) <{{1}} (0 >> R)))
tm_bounce_000
    (L : tape) (R : tape) : ((L {{2}}> (0 >> (0 >> (0 >> R)))) [target_tm]⊢^{5} (L <{{0}} (1 >> (0 >> (1 >> R)))))
symRunB_sound
    (n : ℕ) {dirR dirR' : Bool} {q q' : RawQ} {l r l' r' : List Bool} (h : symRunB n dirR q l r = some (dirR', q', l', r')) (R : tape) : (symCfgB dirR q l r R) [target_tm]⊢^{n} (symCfgB dirR' q' l' r' R)
tm_mAL_L011_3_special
    (R : tape) : ((appendB specialInitLB blank <{{0}} appendB specialInitRB R) [target_tm]⊢^{361} (blank {{2}}> appendB specialExpRB R))
halt_mCR_001
    (L R : tape) : ∃ cfg_h, ((L {{2}}> (0 >> 0 >> 1 >> R)) [target_tm]⊢^{2} cfg_h) ∧ (step target_tm cfg_h).isNone
halt_mCR_0_111
    (L R : tape) : ∃ cfg_h, (((0 >> L) {{2}}> (1 >> 1 >> 1 >> R)) [target_tm]⊢^{6} cfg_h) ∧ (step target_tm cfg_h).isNone
one_sided_word_stack_halt_sound
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
tm_mCR_R01_prefix
    (d : ℕ) (L : List (TokL × ℕ)) (r2 : tape) : ((encGuardedHalf specL L {{2}}> (([01] ^ (d + 1)) +> (0 >> r2))) [target_tm]⊢^{2 * d + 3} (encGuardedHalf specL (lOutR01 d L) {{2}}> r2))
one_sided_word_stack_step_sound
    ∀ s s', evalOneSidedValid guardSpec s = true → stepStack s = some s' → evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode) (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R) (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R) s.L s'.L s.R s'.R n ∧ (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧ (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧ ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `C> 0 0 1` | 2 | 1 of 2 cells wrong, 10,344,009 times; always the cell 2 to the right | `halt_mCR_001`, `one_sided_word_stack_halt_sound` |
| `0 A> 0 1 1` | 6 | 1 of 3 cells wrong, once; always the cell 2 to the right | `one_sided_word_stack_halt_sound` |
| `0 A> 1 0 1` | 4 | 2 of 3 cells wrong, 5,172,370 times | `one_sided_word_stack_halt_sound` |
| `0 C> 1 1 1` | 6 | 1 of 3 cells wrong, 10,343,716 times | `halt_mCR_0_111`, `one_sided_word_stack_halt_sound` |
| `A> 0 0 0 0 1` | 4 | 1 of 4 cells wrong, once; always the cell 4 to the right | `one_sided_word_stack_halt_sound` |
| `C> 0 1 0 1 1 1` | 9 | 1 of 5 cells wrong, 10,343,716 times | `one_sided_word_stack_halt_sound` |
| `A> 0 0 1 0 0 0 1` | 6 | 2 of 6 cells wrong, once | `one_sided_word_stack_halt_sound` |
| `0 1 1 A> 1 0 0 1` | 9 | 1 of 6 cells wrong, 5,172,084 times; always the cell 1 to the right | `one_sided_word_stack_halt_sound` |

30 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "The token map stops at a parity defect": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../holdouts/HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 12120](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L12120): proved to halt together with `1RB1RF_1RC1RE_1LD---_1RF0LE_0RA1LD_1RA0LF`
- [verify/Eqv_v3.v, line 10305](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L10305): proved to halt together with `1RB0LF_1RC0LB_1RD1RB_1RE1RF_1LD---_0RC1LA`

## Wiki and community tracker

- Tracker class: Counter Class 2.
- Newer tracker: One table, two starts. Two-stack law proved in Rocq. Real starts reach no bad merge in tests while random stacks do. Looking for why.
- Tracker: simulated to: 9.8e12 steps

## Used here

- DeepMind's map ran here for 26,214,399 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.0 steps (trusted).
