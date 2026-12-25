# What others know about 1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_HHH0LD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_HHH0LD.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Halving Tower (2-Adic Stack). Their stated simulation reach: 10^10.4 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD`.
>
> In the **Halving Tower (2-Adic Stack)** family, the machine enters a 3-mode (`mode0`, `modeD`,
> `mode4`) unary stack system (`encUnary`) whose stack-exhaustion branches are excluded by an exact
> `weightS` modulo-4 growth invariant.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack752
    (init []) [target_tm]⊢⁺ evalStackCfg1 .mode0 [1] []
init_reaches_eraInv752
    ∃ cfg₀, ((init []) [target_tm]⊢⁺ cfg₀) ∧ EraInv752 cfg₀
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
shift_A_right_1
    ∀ (k : ℕ) (l r : tape), (l {{0}}> (([1] ^ k) +> r)) [target_tm]⊢* ((l <+ ([1] ^ k)) {{0}}> r)
shift_B_left_1
    ∀ (k : ℕ) (l r : tape), ((l <+ ([1] ^ k)) <{{1}} r) [target_tm]⊢* (l <{{1}} (([1] ^ k) +> r))
bounce_A
    (l : tape) (c : ℕ) (r : tape) : (((0 >> l) <+ ([1] ^ c)) {{0}}> (0 >> (1 >> r))) [target_tm]⊢⁺ (((0 >> (1 >> l)) <+ ([1] ^ (c + 1))) {{0}}> r)
drain_encUnary_A
    ∀ (R : List ℕ) (L : List ℕ) (c : ℕ), ∃ cfg', ((((0 >> encUnary L) <+ ([1] ^ c)) {{0}}> (0 >> encUnary R)) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem1 cfg'
drain_scan_ws
    (R : List ℕ) : ∀ (ws : List ScanWord752) (L : List ℕ) (c : ℕ), ∃ cfg', ((((0 >> encUnary L) <+ ([1] ^ c)) {{0}}> (0 >> evalScanRight (encUnary R) ws)) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem1 cfg'
turn_D_on_zero
    (L : List ℕ) (ws : List ScanWord752) (R : List ℕ) : ∃ cfg', (((0 >> encUnary L) <{{3}} (evalScanRight (encUnary R) ws)) [target_tm]⊢⁺ cfg') ∧ IsInStackSystem1 cfg'
eat_pairs_D
    (l : tape) (R : List ℕ) : ∀ (k : ℕ) (ws : List ScanWord752), ∃ (ws' : List ScanWord752), ((l <+ ([1] ^ k)) <{{3}} (evalScanRight (encUnary R) ws)) [target_tm]⊢* ((l <+ ([1] ^ (k % 2))) <{{3}} (evalScanRight (encUnary R) ws'))
scan_encUnary
    (R : List ℕ) : ∀ (L : List ℕ) (k : ℕ) (ws : List ScanWord752), ∃ cfg', ((((0 >> encUnary L) <+ ([1] ^ k)) <{{3}} (evalScanRight (encUnary R) ws)) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone)
step_stack752
    (m : StackMode) (L R : List ℕ) : ∃ cfg', ((evalStackCfg1 m L R) [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone)
drain_encUnary_A_nil
    (L : List ℕ) (c : ℕ) : ((((0 >> encUnary L) <+ ([1] ^ c)) {{0}}> (0 >> encUnary [])) [target_tm]⊢⁺ evalStackCfg1 .mode0 ((c + 1) :: L) [])
drain_scan_ws_nil_exact
    ∀ (ws : List ScanWord752) (L : List ℕ) (c : ℕ), ((((0 >> encUnary L) <+ ([1] ^ c)) {{0}}> (0 >> evalScanRight (encUnary []) ws)) [target_tm]⊢⁺ evalStackCfg1 .mode0 (drainScanOut ws L c) [])
turn_D_on_zero_nil_exact
    (L : List ℕ) (ws : List ScanWord752) : (((0 >> encUnary L) <{{3}} (evalScanRight (encUnary []) ws)) [target_tm]⊢⁺ evalStackCfg1 .mode0 (turnDOut L ws) [])
eat_pairs_D_exact
    (l : tape) (R : List ℕ) : ∀ (k : ℕ) (ws : List ScanWord752), ((l <+ ([1] ^ k)) <{{3}} (evalScanRight (encUnary R) ws)) [target_tm]⊢* ((l <+ ([1] ^ (k % 2))) <{{3}} (evalScanRight (encUnary R) (eatPairsWs k ws)))
scan_encUnary_nil_exact
    ∀ (L : List ℕ) (k : ℕ) (ws : List ScanWord752), (weightS L + k) % 2 = 0 → ((((0 >> encUnary L) <+ ([1] ^ k)) <{{3}} (evalScanRight (encUnary []) ws)) [target_tm]⊢⁺ evalStackCfg1 .mode0 (scanOut L k ws) [])
step_mode0_exact
    (L : List ℕ) (hev : weightS L % 2 = 0) : (evalStackCfg1 .mode0 L []) [target_tm]⊢⁺ (evalStackCfg1 .mode0 (nextStack752 L) [])
eraInv752_nonhalting_step
    (cfg : Cfg (Fin 2) (Fin 6)) (h : EraInv752 cfg) : ∃ L' : List ℕ, (cfg [target_tm]⊢⁺ evalStackCfg1 .mode0 L' []) ∧ weightS L' ≥ 4
step_mode0_iter_exact
    ∀ (n : ℕ) (L : List ℕ), (∀ j < n, weightS (nextStack752^[j] L) % 2 = 0) → (evalStackCfg1 .mode0 L []) [target_tm]⊢* (evalStackCfg1 .mode0 (nextStack752^[n] L) [])
scan_odd_tail_halts
    (R : List ℕ) : ∀ (L : List ℕ) (k : ℕ) (ws : List ScanWord752), k % 2 = 1 → (∀ d ∈ L, d % 2 = 1) → ∃ cfg', ((((0 >> encUnary L) <+ ([1] ^ k)) <{{3}} (evalScanRight (encUnary R) ws)) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
step_mode0_even_head_odd_tail_halts
    (d : ℕ) (L' R : List ℕ) (hd : d % 2 = 0) (hL' : ∀ x ∈ L', x % 2 = 1) : ∃ cfg', ((evalStackCfg1 .mode0 (d :: L') R) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
eraInv752_counterexample_2_0_halts
    EraInv752 (evalStackCfg1 .mode0 [2, 0] []) ∧ nextStack752 [2, 0] = [4, 3] ∧ ∃ cfg', ((evalStackCfg1 .mode0 [2, 0] []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
hub752_c1_0_0_halts
    EraInv752 (evalStackCfg1 .mode0 (hubCfg 1 0 0) []) ∧ nextStack752 (hubCfg 1 0 0) = [4, 5, 1] ∧ ∃ cfg', ((evalStackCfg1 .mode0 (hubCfg 1 0 0) []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
hub752_c5_0_0_halts
    EraInv752 (evalStackCfg1 .mode0 (hubCfg 5 0 0) []) ∧ nextStack752 (hubCfg 5 0 0) = [4, 7, 3] ∧ ∃ cfg', ((evalStackCfg1 .mode0 (hubCfg 5 0 0) []) [target_tm]⊢⁺ cfg') ∧ (step target_tm cfg').isNone
rule_modeD_zero
    (L R : List ℕ) : (evalStackCfg1 .modeD (0 :: L) R) [target_tm]⊢⁺ (evalStackCfg1 .mode4 L R)
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m (x :: z :: L) R) (evalStackCfg1 m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ) (g : ℕ → ℕ) (f : List ℕ → List ℕ), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg1 m L (x :: z :: R)) (evalStackCfg1 m' (f L) (g z :: R)))
multiStep_trans_aux
    ∀ {n₁ n₂ : ℕ} {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}, multiStep target_tm c₁ n₁ = some c₂ → multiStep target_tm c₂ n₂ = some c₃ → multiStep target_tm c₁ (n₁ + n₂) = some c₃
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h_in : IsInStackSystem1 cfg) : ∃ cfg', (cfg [target_tm]⊢⁺ cfg') ∧ (IsInStackSystem1 cfg' ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 D> 1` | 2 | 1 of 2 cells wrong, 1,119 times | `scan_odd_tail_halts` |
| `0 0 1 C> 0` | 3 | 1 of 3 cells wrong, once; always the cell 2 to the left | `step_mode0_even_head_odd_tail_halts` |
| `0 0 1 1 D> 1` | 4 | 1 of 4 cells wrong, 1,325 times | `scan_odd_tail_halts` |
| `0 0 1 1 1 C> 0` | 5 | 1 of 5 cells wrong, 2 times | `step_mode0_even_head_odd_tail_halts` |
| `0 0 1 1 0 D> 1` | 5 | 1 of 5 cells wrong, 207 times | `scan_odd_tail_halts` |
| `0 0 1 1 0 1 C> 0` | 6 | 2 of 6 cells wrong, once | `step_mode0_even_head_odd_tail_halts` |
| `0 0 1 1 1 1 D> 1` | 6 | 1 of 6 cells wrong, 1,323 times | `scan_odd_tail_halts` |
| `0 0 1 1 1 1 1 C> 0` | 7 | 1 of 7 cells wrong, 5 times; always the cell 6 to the left | `step_mode0_even_head_odd_tail_halts` |

102 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../holdouts/HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Newer tracker: Twin tables in the Cubic Mess class.
- Tracker: simulated to: 8.2e20 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^27.0 steps (trusted).
