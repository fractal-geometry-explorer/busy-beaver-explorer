# What others know about 1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_HHH0RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_HHH0RB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Halving Tower (2-Adic Stack). Their stated simulation reach: 10^13.8 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB`.
>
> In the **Halving Tower (2-Adic Stack)** family, the machine enters a 3-mode (`mode0`, `modeD0`,
> `modeD1`) unary stack system (`encUnary`) whose right-stack exhaustion branch is ruled out by a
> certified weight growth law (`weightS` grows by `+4` modulo `4`).

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack0555
    (init []) [target_tm]⊢⁺ evalStackCfg .mode0 [] [3]
init_reaches_eraInv516
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ EraInv516 cfg₀
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List ℕ), ReachesPlus target_tm (init []) (evalStackCfg1 m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ a ∈ L_g ++ R_g, 1 ≤ a)
step_plus_of_step_star
    {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} (h₁ : step target_tm c₁ = some c₂) (h₂ : c₂ [target_tm]⊢* c₃) : c₁ [target_tm]⊢⁺ c₃
step_star_trans
    {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} (h₁ : c₁ [target_tm]⊢* c₂) (h₂ : c₂ [target_tm]⊢* c₃) : c₁ [target_tm]⊢* c₃
step_plus_trans
    {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : c₂ [target_tm]⊢⁺ c₃) : c₁ [target_tm]⊢⁺ c₃
step_star_plus_trans
    {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} (h₁ : c₁ [target_tm]⊢* c₂) (h₂ : c₂ [target_tm]⊢⁺ c₃) : c₁ [target_tm]⊢⁺ c₃
step_plus_star_trans
    {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)} (h₁ : c₁ [target_tm]⊢⁺ c₂) (h₂ : c₂ [target_tm]⊢* c₃) : c₁ [target_tm]⊢⁺ c₃
shift_D_right_1
    ∀ (k : ℕ) (l r : tape), (l {{3}}> (([1] ^ k) +> r)) [target_tm]⊢* ((l <+ ([1] ^ k)) {{3}}> r)
shift_C_left_1
    ∀ (k : ℕ) (l r : tape), ((l <+ ([1] ^ k)) <{{2}} r) [target_tm]⊢* (l <{{2}} (([1] ^ k) +> r))
sweep_D_to_C
    (l : tape) (c : ℕ) (r : tape) : ((l << 1) <{{3}} (([1] ^ c) +> (0 >> r))) [target_tm]⊢⁺ (l <{{2}} (([1] ^ c) +> (0 >> (1 >> r))))
drain_encUnary_D
    ∀ (L : List ℕ) (c : ℕ) (R : List ℕ), ∃ cfg', (((encUnary L) <{{3}} (([1] ^ c) +> (0 >> encUnary R))) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
rule_modeD_pop_left
    (a : ℕ) (L : List ℕ) (c : ℕ) (R : List ℕ) : ((encUnary (a :: L)) <{{3}} (([1] ^ c) +> (0 >> encUnary R))) [target_tm]⊢⁺ ((encUnary L) <{{3}} (([1] ^ ((a + c) + 1)) +> (0 >> encUnary (bumpR R))))
drain_scan_ws
    (L : List ℕ) : ∀ (ws : List ScanWord0555) (c : ℕ) (R : List ℕ), ∃ cfg', (((evalScanLeft (encUnary L) ws) <{{3}} (([1] ^ c) +> (0 >> encUnary R))) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
turn_B_on_zero
    (L : List ℕ) (ws : List ScanWord0555) (R : List ℕ) : ∃ cfg', (((evalScanLeft (encUnary L) ws) {{1}}> (0 >> encUnary R)) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem cfg'
eat_pairs_B
    (L : List ℕ) (r : tape) : ∀ (k : ℕ) (ws : List ScanWord0555), ∃ (ws' : List ScanWord0555), ((evalScanLeft (encUnary L) ws) {{1}}> (([1] ^ k) +> r)) [target_tm]⊢* ((evalScanLeft (encUnary L) ws') {{1}}> (([1] ^ (k % 2)) +> r))
scan_encUnary
    (L : List ℕ) : ∀ (R : List ℕ) (k : ℕ) (ws : List ScanWord0555), ∃ cfg', (((evalScanLeft (encUnary L) ws) {{1}}> (([1] ^ k) +> (0 >> encUnary R))) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
step_stack0555
    (m : StackMode) (L R : List ℕ) : ∃ cfg', ((evalStackCfg m L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
drain_encUnary_D_nil
    (c : ℕ) (R : List ℕ) : (((encUnary []) <{{3}} (([1] ^ c) +> (0 >> encUnary R))) [target_tm]⊢⁺ evalStackCfg .mode0 [] (c :: R))
drain_scan_ws_nil_exact
    ∀ (ws : List ScanWord0555) (c : ℕ) (R : List ℕ), (((evalScanLeft (encUnary []) ws) <{{3}} (([1] ^ c) +> (0 >> encUnary R))) [target_tm]⊢⁺ evalStackCfg .mode0 [] (drainScanOut ws c R))
turn_B_on_zero_nil_exact
    (ws : List ScanWord0555) (R : List ℕ) : (((evalScanLeft (encUnary []) ws) {{1}}> (0 >> encUnary R)) [target_tm]⊢⁺ evalStackCfg .mode0 [] (turnBOut ws R))
eat_pairs_B_exact
    (L : List ℕ) (r : tape) : ∀ (k : ℕ) (ws : List ScanWord0555), ((evalScanLeft (encUnary L) ws) {{1}}> (([1] ^ k) +> r)) [target_tm]⊢* ((evalScanLeft (encUnary L) (eatPairsWs k ws)) {{1}}> (([1] ^ (k % 2)) +> r))
scan_encUnary_nil_exact
    ∀ (R : List ℕ) (k : ℕ) (ws : List ScanWord0555), (weightS R + k) % 2 = 0 → (((evalScanLeft (encUnary []) ws) {{1}}> (([1] ^ k) +> (0 >> encUnary R))) [target_tm]⊢⁺ evalStackCfg .mode0 [] (scanOut R k ws))
step_mode0_exact
    (R : List ℕ) (hev : weightS R % 2 = 0) : (evalStackCfg .mode0 [] R) [target_tm]⊢⁺ (evalStackCfg .mode0 [] (nextStack516 R))
eraInv516_nonhalting_step
    (cfg : Cfg (Fin 2) (Fin 6)) (h : EraInv516 cfg) : ∃ R' : List ℕ, (cfg [target_tm]⊢⁺ evalStackCfg .mode0 [] R') ∧ weightS R' ≥ 4
step_mode0_iter_exact
    ∀ (n : ℕ) (R : List ℕ), (∀ j < n, weightS (nextStack516^[j] R) % 2 = 0) → (evalStackCfg .mode0 [] R) [target_tm]⊢* (evalStackCfg .mode0 [] (nextStack516^[n] R))
scan_odd_tail_halts
    (L : List ℕ) : ∀ (R : List ℕ) (k : ℕ) (ws : List ScanWord0555), k % 2 = 1 → (∀ d ∈ R, d % 2 = 1) → ∃ cfg', (((evalScanLeft (encUnary L) ws) {{1}}> (([1] ^ k) +> (0 >> encUnary R))) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_mode0_even_head_odd_tail_halts
    (L : List ℕ) (d : ℕ) (R' : List ℕ) (hd : d % 2 = 0) (hR' : ∀ x ∈ R', x % 2 = 1) : ∃ cfg', ((evalStackCfg .mode0 L (d :: R')) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
eraInv516_counterexample_0_0_halts
    EraInv516 (evalStackCfg .mode0 [] [00]) ∧ ∃ cfg', ((evalStackCfg .mode0 [] [00]) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
hub516_c8_5_4_halts
    EraInv516 (evalStackCfg .mode0 [] (hubCfg 8 5 4)) ∧ nextStack516^[3] (hubCfg 8 5 4) = [16, 27, 9] ∧ ∃ cfg', ((evalStackCfg .mode0 [] (hubCfg 8 5 4)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z :: R)))
multiStep_trans_aux
    ∀ {n₁ n₂ : ℕ} {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}, multiStep target_tm c₁ n₁ = some c₂ → multiStep target_tm c₂ n₂ = some c₃ → multiStep target_tm c₁ (n₁ + n₂) = some c₃
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 1 0 0` | 2 | 1 of 2 cells wrong, 1,045 times | `scan_odd_tail_halts` |
| `A> 0 1 0 0` | 3 | 1 of 3 cells wrong, once; always the cell 1 to the right | `step_mode0_even_head_odd_tail_halts` |
| `B> 1 1 1 0 0` | 4 | 1 of 4 cells wrong, 1,246 times | `scan_odd_tail_halts` |
| `A> 0 1 1 1 0 0` | 5 | 1 of 5 cells wrong, once; always the cell 4 to the right | `step_mode0_even_head_odd_tail_halts` |
| `B> 1 0 1 1 0 0` | 5 | 1 of 5 cells wrong, 202 times | `scan_odd_tail_halts` |
| `A> 0 1 0 1 1 0 0` | 6 | 1 of 6 cells wrong, once; always the cell 2 to the right | `step_mode0_even_head_odd_tail_halts` |
| `B> 1 1 1 1 1 0 0` | 6 | 1 of 6 cells wrong, 1,246 times | `scan_odd_tail_halts` |
| `A> 0 1 1 1 1 1 0 0` | 7 | 1 of 7 cells wrong, 5 times | `step_mode0_even_head_odd_tail_halts` |

112 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_Misc.v, line 397](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc.v#L397): proved to halt together with `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1RA1RE_---0LD`

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Newer tracker: Twin tables in the Cubic Mess class.
- Tracker: simulated to: 6.9e20 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^108.0 steps (trusted).
