# What others know about 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1REHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1REHHH.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^438.7 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
chk
    {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (n : ℕ) (q q' : Fin 6) (ls rs ls' rs' : List (Fin 2)) (l r : tape) (h₁ : c₁ = (ls +> l) {{q}}> (rs +> r)) (h₂ : c₂ = (ls' +> l) {{q'}}> (rs' +> r)) (hc : checkHeadRight false false target_tm n q ls rs q' ls' rs' = true) : c₁ [target_tm]⊢^{n} c₂
walkOnesLeftC
    ∀ (k : ℕ) (l r : tape), (([1] ^ k +> l) <{{2}} r) [target_tm]⊢^{k} (l <{{2}} ([0] ^ k +> r))
shiftOnesLeftD
    ∀ (k : ℕ) (l r : tape), (([1] ^ k +> l) <{{3}} ([0] +> r)) [target_tm]⊢^{3 * k} (l <{{3}} ([0] +> ([1] ^ k +> r)))
walkPairsB
    ∀ (q : ℕ) (l r : tape), (l {{1}}> ([1] ^ (2 * q) +> r)) [target_tm]⊢^{2 * q} (([01] ^ q +> l) {{1}}> r)
finishOnesB_raw
    (m : ℕ) (L_at_B : List (TokL × ℕ)) (Rs : List (TokR × ℕ)) : ((eL L_at_B) {{1}}> ([1] ^ m +> eR Rs)) [target_tm]⊢^{m} evalCfg (finishOnesB L_at_B m Rs)
bounceTailB_raw
    (tailL : List (TokL × ℕ)) (r_ones extra : ℕ) (Rs : List (TokR × ℕ)) {s' : Sys} (hr : 1 ≤ r_ones) (hb : bounceTailB tailL r_ones extra Rs = some s') : ((eL tailL) <{{3}} ([0] +> ([1] ^ (r_ones + extra) +> eR Rs))) [target_tm]⊢^{3 + (r_ones + extra - 1)} evalCfg s'
stepClO01_h4
    (l r : tape) : (([01] +> l) <{{2}} r) [target_tm]⊢^{4} (l <{{3}} ([0] +> ([1] ^ 1 +> r)))
stepClO01_raw
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) {s1 : Sys} (hs : stepClO01 L R = some s1) : ∃ n1, 7 ≤ n1 ∧ ((eL L) <{{2}} (eR R)) [target_tm]⊢^{n1} evalCfg s1
stepBrO01_raw
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) {s2 : Sys} (hs : stepBrO01 L R = some s2) : ∃ n2, 8 ≤ n2 ∧ ((eL L) {{1}}> (eR R)) [target_tm]⊢^{n2} evalCfg s2
stepClChain_raw
    (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) {s' : Sys} (hs : stepClChain L R = some s') : ∃ n, 7 ≤ n ∧ ((eL L) <{{2}} (eR R)) [target_tm]⊢^{n} evalCfg s'
sweepErW001
    (L : List (TokL × ℕ)) (d : ℕ) (rest : List (TokR × ℕ)) : (evalCfg (mkSys .ER L ((.W001, d) :: rest))) [target_tm]⊢^{3 * (d + 1)} evalCfg (mkSys .ER (pushO1 (3 * d + 2) L) rest)
stepErBody_sound
    {d0 : ℕ} {xs : List (TokL × ℕ)} {R : List (TokR × ℕ)} {s' : Sys} (rL rR : Fin 0 → ℕ) (hmL : MergedRunFrames specL ((.O1, d0) :: xs)) (hmR : MergedRunFrames specR R) (haR : AnchoredFrames specR R) (hxs_ne : xs ≠ []) (hep : isEpL xs = false) (hvS : validSlStruct xs = true) (hd0_mod : d0 % 3 = 0) (hok_er : okEr (d0 / 3) (compSl xs) (stackBitLen specL xs) R true = true) (hsm : stepErBody ((.O1, d0) :: xs) R = some s') : ValidState s' ∧ ∃ n, 2 ≤ n ∧ (∀ dR restR, R = (.Z00, dR) :: restR → d0 + 2 ≤ n) ∧ StrictFrameProgress specL specR ⟨.ER, rL, rR, (.O1, d0) :: xs, R⟩ s' n ∧ ((evalCfg ⟨.ER, rL, rR, (.O1, d0) :: xs, R⟩) [target_tm]⊢^{n} evalCfg s')
word_run_step_sound
    ∀ s s', ValidState s → stepMacro s = some s' → ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧ ((evalCfg s) [target_tm]⊢^{n} evalCfg s')
stepErBody_none_halts
    {d0 : ℕ} {xs : List (TokL × ℕ)} {R : List (TokR × ℕ)} (rL rR : Fin 0 → ℕ) (hmL : MergedRunFrames specL ((.O1, d0) :: xs)) (hmR : MergedRunFrames specR R) (haR : AnchoredFrames specR R) (hxs_ne : xs ≠ []) (hep : isEpL xs = false) (hvS : validSlStruct xs = true) (hd0_mod : d0 % 3 = 0) (hok_er : okEr (d0 / 3) (compSl xs) (stackBitLen specL xs) R true = true) (hsm : stepErBody ((.O1, d0) :: xs) R = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 8 ∧ ((evalCfg ⟨.ER, rL, rR, (.O1, d0) :: xs, R⟩) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
stepMacro_none_halts
    ∀ s, ValidState s → stepMacro s = none → ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `E> 0 1 1` | 2 | 1 of 2 cells wrong, 6,818,161 times | `stepErBody_none_halts` |
| `0 0 1 0 1 0 1 1 E> 0 0 0` | 76 | 2 of 10 cells wrong, 1,688,077 times | `stepErBody_none_halts` |
| `0 0 0 0 1 0 1 1 1 1 E> 0 0 0` | 108 | 2 of 12 cells wrong, 1,688,077 times | `stepErBody_none_halts` |
| `0 1 0 1 0 1 E> 0 0 0 1 1 0 1 1` | 37 | 2 of 13 cells wrong, 2 times | `stepErBody_none_halts` |
| `0 1 0 1 0 1 0 1 1 1 E> 0 0 0 1` | 75 | 1 of 13 cells wrong, 3 times; always the cell 2 to the left | `stepErBody_none_halts` |
| `0 0 1 0 1 0 1 1 1 1 1 E> 0 0 0 0 1 1` | 85 | 3 of 16 cells wrong, 422,021 times | `stepErBody_none_halts` |
| `0 0 1 0 1 0 1 0 1 1 1 1 1 1 1 E> 0 0 0 1` | 169 | 3 of 18 cells wrong, 846,096 times | `stepErBody_none_halts` |
| `0 0 0 1 0 1 0 1 1 1 1 1 1 1 1 E> 0 0 0 1` | 225 | 3 of 18 cells wrong, 426,133 times | `stepErBody_none_halts` |

19 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "The counter is never exactly 2^(B-1) at a one-block anomaly": end of a case we reduce to. Our proof has one direction: no halt unless the orbit reaches the named case. The shape is the tape at the end of such a case. That it halts was never in doubt; what is open is whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 7893](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L7893): proved to halt together with `1LB0LF_1RC1LE_0RD0RC_1LD0LB_1LA0LB_1RA---`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Near tables: tokens, then a binary counter in 2-cell digits. Local rules proved in Rocq for most of the family. The state before the halt is entered only at overflows. No proof.
- Tracker: simulated to: 6.0e14 steps

## Used here

- DeepMind's word-run map ran here for 100,000,000 macro steps (5 December), no halt.
- DeepMind's map ran here for 17,301,503 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^10.3 steps (trusted).
- DeepMind states a deeper reach (10^438.7).
