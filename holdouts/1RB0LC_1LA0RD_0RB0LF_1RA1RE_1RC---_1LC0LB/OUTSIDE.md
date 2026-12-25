# What others know about 1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB.lean](https://github.com/google-deepmind/cryptids/blob/5eb4b21/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB.lean) (pull request 108, open at `5eb4b21`): reduction to a list of tape segments.
- [SolutionPart1.lean](https://github.com/google-deepmind/cryptids/blob/5eb4b21/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB/SolutionPart1.lean) (pull request 108, open at `5eb4b21`): reduction to a list of tape segments.
- [SolutionPart0.lean](https://github.com/google-deepmind/cryptids/blob/5eb4b21/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB/SolutionPart0.lean) (pull request 108, open at `5eb4b21`): reduction to a list of tape segments.
- [SolutionPart2.lean](https://github.com/google-deepmind/cryptids/blob/5eb4b21/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB/SolutionPart2.lean) (pull request 108, open at `5eb4b21`): reduction to a list of tape segments.
- [SolutionPart3.lean](https://github.com/google-deepmind/cryptids/blob/5eb4b21/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RCHHH_1LC0LB/SolutionPart3.lean) (pull request 108, open at `5eb4b21`): reduction to a list of tape segments.
- Their family name: None. Their stated simulation reach: 10^12.0 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Pure-kernel Lean 4.33.1 (`-DautoImplicit=false`, zero warnings, zero `sorry`, zero `native_decide`,
> zero `Classical.em`, axioms `propext`, `Quot.sound`, `Classical.choice` only).
>
> Contents:
> 1. Exact `DB(2, 5)` lookahead right-tape prefix-hereditary credit invariant `PrefixOkWR` / `InvR`:
>    - `clWeightR` (1 nonzero trigram `(0, 1, 1) -> 1`, non-negative `potLR`).
>    - `wrWeight` (5 pattern arms in `{-1, 0, 1}`, with `wrWeight 1 (1, _, _, _, _) = -1` and
>      `wrWeight a cr <= 1`).
>    - `hR` (13 pattern arms in `{0, 1, 2}`, with `hR .B (1, 0) cr <= 1`).
> 2. Pure-kernel `decide` certification (`invR_step18`) that `InvR` is preserved across all 18
>    `SRS18` rules (up to immediate `C 11` halting), plus unconditional `invR_of_mC_entry`.
> 3. Constructive `SEG-1` `IsTrulyNowhereDenseHalf` theorem (`isTrulyNowhereDenseHalf_of_prefixOkWR`)
>    excluding open cylinder `1^(n + 3)` on any segmented half-tape whose valid states are either
>    empty (`default`) or evaluate to `r +> default` satisfying `PrefixOkWR 1 r`.
> 4. Constructive `SEG-1` `IsTrulyNowhereDenseHalf` helper (`isTrulyNowhereDenseHalf_of_nil_or_validMC`)
>    for half-tapes whose valid states are either empty (`default`) or `body ++ [1]` with `ValidMC`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_487_in_155_reaches_mC
    ReachesPlus tm155 ⟨some 3, ⟨0, default, default⟩⟩ (evalMC [1110])
init_reaches_segmented_system
    ∃ s₀ : SegState, ValidSeg s₀ ∧ ((init []) [target_tm]⊢⁺ evalCfg s₀)
mC_entry_reachesPlus
    (l : List (Fin 2)) : ReachesPlus tm155 (evalMC l) (evalTracked18 (.B, 0 :: l, [01]))
exit_C1_reachesPlus
    (l : List (Fin 2)) : ReachesPlus tm155 (evalTracked18 (.C, l, [1])) (evalMC (1 :: 1 :: 1 :: 0 :: l))
exit_B1_nil_reachesPlus
    ReachesPlus tm155 (evalTracked18 (.B, [1], [])) (evalMC [1])
mC_nil_reachesPlus_110
    ReachesPlus tm155 (evalMC []) (evalMC [110])
reachesPlus_conj_of_tableIso
    {M_tgt M_src : Machine (Fin 2) (Fin 6)} {σ : Fin 6 → Fin 6} {f : Bool} (h_iso : ∀ (q : Fin 6) (a : Fin 2), M_tgt (σ q) a = (M_src q a).map (Counter.conjOut σ f)) {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : c₁ [M_src]⊢⁺ c₂) : (Counter.conjCfg σ f c₁) [M_tgt]⊢⁺ (Counter.conjCfg σ f c₂)
multiStepWin_sound
    {M : Machine (Fin 2) (Fin 6)} {bL bR : Bool} {l r : tape} (hL : bL = true → l = default) (hR : bR = true → r = default) : ∀ (n : ℕ) {q q' : Fin 6} {dR dR' : Bool} {ls rs ls' rs' : List (Fin 2)}, multiStepWin M bL bR n (q, dR, ls, rs) = some (q', dR', ls', rs') → ReachesIn M n (evalWin l r q dR ls rs) (evalWin l r q' dR' ls' rs')
checkWin_sound
    {M : Machine (Fin 2) (Fin 6)} {bL bR : Bool} {l r : tape} (hL : bL = true → l = default) (hR : bR = true → r = default) {n : ℕ} {q q' : Fin 6} {dR dR' : Bool} {ls rs ls' rs' : List (Fin 2)} (h : checkWin M bL bR n q dR ls rs q' dR' ls' rs' = true) : ReachesIn M n (evalWin l r q dR ls rs) (evalWin l r q' dR' ls' rs')
checkWin_reachesPlus
    {M : Machine (Fin 2) (Fin 6)} {bL bR : Bool} {l r : tape} (hL : bL = true → l = default) (hR : bR = true → r = default) {n : ℕ} (hn : 0 < n) {q q' : Fin 6} {dR dR' : Bool} {ls rs ls' rs' : List (Fin 2)} (h : checkWin M bL bR n q dR ls rs q' dR' ls' rs' = true) : (evalWin l r q dR ls rs) [M]⊢⁺ (evalWin l r q' dR' ls' rs')
checkWinHalt_sound
    {M : Machine (Fin 2) (Fin 6)} {bL bR : Bool} {l r : tape} (hL : bL = true → l = default) (hR : bR = true → r = default) {n : ℕ} (hn : 0 < n) {q : Fin 6} {dR : Bool} {ls rs : List (Fin 2)} (h : checkWinHalt M bL bR n q dR ls rs = true) : ∃ cfg', ((evalWin l r q dR ls rs) [M]⊢⁺ cfg') ∧ (step M cfg').isNone = true
rule_wall_sound
    (q q' : Mode18) (ls ls' rs rs' r_tail : List (Fin 2)) (n : ℕ) (hchk : checkWin tm155 true false n (mode18State q) true (ls ++ [1]) (1 :: rs) (mode18State q') true (ls' ++ [1]) (1 :: rs') = true) : ReachesIn tm155 n (evalTracked18 (q, ls, rs ++ r_tail)) (evalTracked18 (q', ls', rs' ++ r_tail))
rule_int_sound
    (q q' : Mode18) (ls ls' l_tail rs rs' r_tail : List (Fin 2)) (n : ℕ) (hchk : checkWin tm155 false false n (mode18State q) true ls (1 :: rs) (mode18State q') true ls' (1 :: rs') = true) : ReachesIn tm155 n (evalTracked18 (q, ls ++ l_tail, rs ++ r_tail)) (evalTracked18 (q', ls' ++ l_tail, rs' ++ r_tail))
rule_int_sound_L
    (q q' : Mode18) (ls ls' l_tail rs rs' r_tail : List (Fin 2)) (n : ℕ) (hchk : checkWin tm155 false false n (mode18State q) true ls (1 :: rs) (mode18State q') false (1 :: ls') rs' = true) : ReachesIn tm155 n (evalTracked18 (q, ls ++ l_tail, rs ++ r_tail)) (evalTracked18 (q', ls' ++ l_tail, rs' ++ r_tail))
step18_sound
    {c c' : Cfg18} {n : ℕ} (h : step18 c = some (n, c')) : 0 < n ∧ ReachesIn tm155 n (evalTracked18 c) (evalTracked18 c')
step18_C11_halts
    (l r' : List (Fin 2)) : ∃ cfg', ((evalTracked18 (.C, l, 1 :: 1 :: r')) [tm155]⊢⁺ cfg') ∧ (step tm155 cfg').isNone = true
trace18_reachesStar
    ∀ (tr : List Cfg18) (c : Cfg18), (match tr with | [] => True | c₁ :: _ => ∃ n, step18 c = some (n, c₁)) → (∀ i (hi : i + 1 < tr.length), ∃ n, step18 (tr[i]'(by omega)) = some (n, tr[i + 1]'hi)) → ReachesStar target_tm (Counter.conjCfg sigma155To487 false (evalTracked18 c)) (Counter.conjCfg sigma155To487 false (evalTracked18 (tr.getLastD c)))
step155_sound_4mode
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ Counter.conjCfg sigma155To487 false cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg155 s') ∨ (step tm155 cfg').isNone)
segmented_step_sound
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    ∀ s, ValidSeg s → ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `B> 1 1 1` | 2 | 1 of 2 cells wrong, 667,101 times | `step18_C11_halts` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `checkWinHalt_sound`. Read them in their file.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Monotone list.
- Newer tracker: One table, three starts: a monotone list. It can only halt from certain left-end words, and none matches a real state so far.
- Tracker: simulated to: 2.0e14 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^25.0 steps (native).
