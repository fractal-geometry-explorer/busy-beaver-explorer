# What others know about 1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RDHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RDHHH.lean) (main at `b4d84c3`): reduction to two stacks of (word, repeat count) pairs.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepStack`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Standalone kernel-verified `HasOneSidedWordStackReduction target_tm` (`Option B`) witness:
> - **6 nullary control modes (`StackMode`, 6 ≤ 6):** `mAR`, `mBR0`, `mBR1`, `mCL`, `mDR`, `mEL`,
>   eliminating raw halting control state `q_elim = 5` (`F`). Splitting `B>` into `mBR0` (`modePfxR = []`,
>   head bit `0`) and `mBR1` (`modePfxR = [1]`, head bit `1`) exposes `(.w4, d)` directly at the top
>   of `R` for immediate `PopsTop` word-run sweep emission.
> - **Bare `stride = 1, offset = 1, base = []` word alphabets (`3 ≤ 5` on `L`, `4 ≤ 5` on `R`):**
>   - `TokL`: `z = [0]`, `o = [1]`, **`w = [0, 1, 1, 1]`** (designated `tL`).
>   - `TokR`: `z = [0]`, `o = [1]`, `w2 = [0, 1]`, **`w4 = [0, 0, 0, 1]`** (designated `tR`).
> - **One-sided `K = 4` right-tape bottom-up DFA (`ndDfaStates = 22 ≤ 47`, `Fin 23`, 20 reachable
>   states `{0..19}` + dead state `16`):** zero-fixed-point (`stepR0Nat 0 = 0`), seeded strictly from
>   `(mode, L.take 4)` via `tagWordStackCount` (`4` leading left tape bits in `Fin 16`, ZERO global `L`
>   DFA and ZERO `L × R` bilateral table!). Certifies `IsTrulyNowhereDenseFamily` on `.rightSide` via
>   the absorbing dead factor **`[0, 1, 1, 1, 1, 0, 1]`**.
> - **Exact `step_none_halts` (`n_h ≤ 3 ≤ 64`):** `mBR1` on `.o` (`n_h = 1`), `mAR` on `.w2(0) :: .o`
>   (`n_h = 2`), and `mDR` on `.z(1) :: .o(d+1)` (`n_h = 3`).
> - **Real blank-tape orbit witnesses:** all `6` modes visited by step `6 ≤ 2048`; total growth
>   `s_27 → s_88` (`12 → 24` bits); right-side growth `s_37 → s_134` (`13 → 25` bits);
>   `orbit_word_sweep_R` (`tR = .w4, d = 3, PopsTop`) at **`k_orbR = 190 ≤ 16384`**;
>   `orbit_word_sweep_L` (`tL = .w, d = 3, PopsTop`) at **`k_orbL = 198 ≤ 16384`**.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 3 longer or further statements are only in the file.

```text
init_reaches_one_sided_word_stack_system
    (init []) [target_tm]⊢⁺ evalStackCfg s₀
multiStep_succ_left
    (c : Cfg (Fin 2) (Fin 6)) (k : ℕ) : multiStep target_tm c (k + 1) = match step target_tm c with | none => none | some c1 => multiStep target_tm c1 k
multiStep_succ_split
    {c c' : Cfg (Fin 2) (Fin 6)} {k : ℕ} (h : multiStep target_tm c (k + 1) = some c') : ∃ c_mid, multiStep target_tm c k = some c_mid ∧ step target_tm c_mid = some c'
multiStep_exists_dirInv
    ∀ {k : ℕ} {d : Bool} {c c' : Cfg (Fin 2) (Fin 6)}, dirInv d c → multiStep target_tm c k = some c' → ∃ d', dirInv d' c'
sweep_C_ones
    ∀ (n : ℕ) (l r : tape), multiStep target_tm (([1] ^ (n + 1) +> l) <{{2}} r) (n + 1) = some (l <{{2}} ([1] ^ (n + 1) +> r))
sweep_D_ones
    ∀ (n : ℕ) (l r : tape), multiStep target_tm (l {{3}}> ([1] ^ (n + 1) +> r)) (n + 1) = some ((([0] ^ (n + 1) +> l)) {{3}}> r)
sweep_E_11
    ∀ (q : ℕ) (l r : tape), multiStep target_tm (([1] ^ (2 * q) +> l) <{{4}} r) (2 * q) = some (l <{{4}} ([01] ^ q +> r)) ∧ (1 ≤ q → GSFinalStepDir target_tm (([1] ^ (2 * q) +> l) <{{4}} r) (2 * q) Dir.left)
sweep_E_w_step
    (l r : tape) : multiStep target_tm ((ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 l)))) <{{4}} r) 4 = some (l <{{4}} (ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 r)))))
sweep_E_w
    ∀ (d : ℕ) (l r : tape), multiStep target_tm (([0111] ^ (d + 1) +> l) <{{4}} r) (4 * (d + 1)) = some (l <{{4}} ([0100] ^ (d + 1) +> r))
sweep_B_w4_step
    (l r : tape) : multiStep target_tm (l {{1}}> (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 0 r))))) 4 = some ((ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0 l)))) {{1}}> r)
sweep_B_w4
    ∀ (d : ℕ) (l r : tape), multiStep target_tm (l {{1}}> ([1000] ^ (d + 1) +> r)) (4 * (d + 1)) = some ((([1110] ^ (d + 1) +> l)) {{1}}> r)
one_sided_word_stack_step_sound
    ∀ s s', evalOneSidedValid guardSpec s = true → stepStack s = some s' → evalOneSidedValid guardSpec s' = true ∧ ∃ n, UnifiedJBLU specL specR (modeIsRight s.mode) (modeIsRight s'.mode) (gsEffCushionLen specL (modePfxL s.mode) s.L) (gsEffCushionLen specR (modePfxR s.mode) s.R) (gsEffCushionLen specL (modePfxL s'.mode) s'.L) (gsEffCushionLen specR (modePfxR s'.mode) s'.R) s.L s'.L s.R s'.R n ∧ (modeIsRight s.mode = true → modeIsRight s'.mode = false → GSFinalStepDir target_tm (evalStackCfg s) n Dir.left) ∧ (modeIsRight s.mode = false → modeIsRight s'.mode = true → GSFinalStepDir target_tm (evalStackCfg s) n Dir.right) ∧ ((evalStackCfg s) [target_tm]⊢^{n} evalStackCfg s')
one_sided_word_stack_halt_sound
    ∀ s, evalOneSidedValid guardSpec s = true → stepStack s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), n_h ≤ 64 ∧ ((evalStackCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 1 1` | 1 | 1 of 1 cells wrong, 31,567,842 times | `one_sided_word_stack_halt_sound` |
| `A> 0 1 1` | 2 | 1 of 2 cells wrong, 31,567,883 times | `one_sided_word_stack_halt_sound` |
| `D> 0 0 1 1` | 3 | 1 of 3 cells wrong, 32,811,592 times | `one_sided_word_stack_halt_sound` |
| `B> 1 0 0 0 1 1` | 5 | 1 of 5 cells wrong, 27,199,273 times | `one_sided_word_stack_halt_sound` |
| `0 0 0 D> 0 0 0 0 1 1` | 17 | 1 of 8 cells wrong, 933,991 times | `one_sided_word_stack_halt_sound` |
| `0 0 B> 1 0 0 0 0 0 1 1` | 21 | 2 of 9 cells wrong, 618,926 times | `one_sided_word_stack_halt_sound` |
| `1 0 D> 0 0 0 1 0 0 0 0 1 1` | 31 | 2 of 11 cells wrong, 497 times | `one_sided_word_stack_halt_sound` |
| `0 0 0 1 1 D> 0 0 0 0 0 0 1 1` | 35 | 3 of 12 cells wrong, 314,692 times | `one_sided_word_stack_halt_sound` |

7 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Spaghetti.
- Newer tracker: Tangled, chaotic tape. No structure that helps a proof yet.
- Tracker: simulated to: 1.4e13 steps

## Used here

- DeepMind's map ran here for 40,894,463 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^13.0 steps (trusted).
