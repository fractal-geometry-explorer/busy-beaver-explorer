# What others know about 1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1REHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1REHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart1.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1REHHH/SolutionPart1.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart0.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1REHHH/SolutionPart0.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart2.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1REHHH/SolutionPart2.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^29.5 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Self-contained kernel-verified Lyapunov proof on `stepBase` (from `SolutionPart0`),
> valid for ALL arbitrary non-canonical `NoTrailingZ ∧ RetDInv` `BaseState`s:
>
> 1. **Primary Global Potential `Phi`**:
>    `Phi s = nP(ls) + nP(rs) - nO(ls) - nO(rs) - nZ(ls) - nZ(rs) + bonusB(mode, tag ls, tag rs)`
>    (`bonusB ∈ {0..3}`): unconditionally monotone (`Phi s' ≥ Phi s`) on all 28 arms of `stepBase`,
>    and implies `bitlen ≤ 3 * popcount + 3` at both extremities whenever `Phi s ≥ 0`.
> 2. **Interior Bitlen Monotonicity**:
>    `bitlen s'.ls + bitlen s'.rs ≤ bitlen s.ls + bitlen s.rs` on every strictly interior step.
> 3. **Secondary Moment Potential `Psi`** (`bonusC ∈ {0..4}`):
>    `Psi s = 2 * (mP ls rs + latentP s * (bitlen ls - 1)) - nO ls + 2 * nZ ls - nZ rs + bonusC`
>    is non-decreasing on all `ΔPhi = 0 ∧ Δbitlen = 0` interior steps and **strictly increases**
>    (`Psi s' ≥ Psi s + 1`) on every `ΔPhi = 0 ∧ Δbitlen = 0` interior direction reversal.
> 4. **Universal Interior Termination (`interior_reaches_extremity_or_halt`)**:
>    2-layer `Nat.strongRecOn` on `(rank1, rank2)` wrapping direct structural `List.rec`
>    same-direction sweeps (`fwd_pass` / `ret_pass`) over `List SideTok`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_segmented_system
    (init []) [target_tm]⊢⁺ evalCfg s₀
fwd_pass
    (r : List SideTok) : ∀ (m : Mode) (ls : Side), isFwd m = true → ls ≠ .nil → NoTrailingZ ls → NoTrailingZ (toksToSide r) → ∃ s', ReachesStar tm207 (encodeBase ⟨m, ls, toksToSide r⟩) (encodeBase s') ∧ PassDone ⟨m, ls, toksToSide r⟩ s'
interior_reaches_extremity_or_halt
    (s : BaseState) (hntzL : NoTrailingZ s.ls) (hntzR : NoTrailingZ s.rs) (hret : RetDInv s) : ∃ s' : BaseState, ReachesStar tm207 (encodeBase s) (encodeBase s') ∧ NoTrailingZ s'.ls ∧ NoTrailingZ s'.rs ∧ RetDInv s' ∧ Phi s' ≥ Phi s ∧ ((s'.ls = .nil ∨ s'.rs = .nil) ∨ (step tm207 (encodeBase s')).isNone)
normalize_extremity
    (s : BaseState) (hntzL : NoTrailingZ s.ls) (hntzR : NoTrailingZ s.rs) (hret : RetDInv s) (hnh : (stepBase s).isSome) (hext : s.ls = .nil ∨ s.rs = .nil) : ∃ s' : BaseState, ReachesStar tm207 (encodeBase s) (encodeBase s') ∧ NoTrailingZ s'.ls ∧ NoTrailingZ s'.rs ∧ RetDInv s' ∧ (stepBase s').isSome ∧ Phi s' ≥ Phi s ∧ IsCanonExtremity s'
step_to_canon_extremity_or_halt_207
    (s : BaseState) (hntzL : NoTrailingZ s.ls) (hntzR : NoTrailingZ s.rs) (hret : RetDInv s) (hnh : (stepBase s).isSome) (hPhi : Phi s ≥ 0) : ∃ cfg' : Cfg (Fin 2) (Fin 6), ((encodeBase s) [tm207]⊢⁺ cfg') ∧ ((∃ s' : BaseState, NoTrailingZ s'.ls ∧ NoTrailingZ s'.rs ∧ RetDInv s' ∧ (stepBase s').isSome ∧ Phi s' ≥ 0 ∧ IsCanonExtremity s' ∧ cfg' = encodeBase s') ∨ (step tm207 cfg').isNone)
checkWin_sound
    {M : Machine (Fin 2) (Fin 6)} {bL bR : Bool} {l r : tape} (hL : bL = true → l = default) (hR : bR = true → r = default) : ∀ (n : ℕ) (q : Fin 6) (dR : Bool) (ls rs : List (Fin 2)) (q' : Fin 6) (dR' : Bool) (ls' rs' : List (Fin 2)), checkWin M bL bR n q dR ls rs q' dR' ls' rs' = true → ReachesIn M n (evalWin l r q dR ls rs) (evalWin l r q' dR' ls' rs')
win207
    {bL bR : Bool} {l r : tape} (hL : bL = true → l = default) (hR : bR = true → r = default) {n : ℕ} {q q' : Fin 6} {dR dR' : Bool} {ls rs ls' rs' : List (Fin 2)} (hc : checkWin tm207 bL bR n q dR ls rs q' dR' ls' rs' = true) : ReachesIn tm207 n (evalWin l r q dR ls rs) (evalWin l r q' dR' ls' rs')
win207_ff
    {l r : tape} {n : ℕ} {q q' : Fin 6} {dR dR' : Bool} {ls rs ls' rs' : List (Fin 2)} (hc : checkWin tm207 false false n q dR ls rs q' dR' ls' rs' = true) : ReachesIn tm207 n (evalWin l r q dR ls rs) (evalWin l r q' dR' ls' rs')
reach_fwdAB_repP
    ∀ (n : ℕ) (l r : tape), ReachesIn tm207 (2 * (n + 1)) (mkCfgR 3 l (append (repP (n + 1)) r)) (mkCfgR (if n % 2 == 0 then 1 else 3) (append (repP (n + 1)) l) r) ∧ ReachesIn tm207 (2 * (n + 1)) (mkCfgR 1 l (append (repP (n + 1)) r)) (mkCfgR (if n % 2 == 0 then 3 else 1) (append (repP (n + 1)) l) r)
reach_fwdB_repO
    ∀ (n : ℕ) (l r : tape), ReachesIn tm207 (n + 1) (mkCfgR 1 l (append (repBit 1 (n + 1)) r)) (mkCfgR 1 (append (repBit 0 (n + 1)) l) r)
reach_retC_repP
    ∀ (n : ℕ) (l r : tape), ReachesIn tm207 (2 * (n + 1)) (mkCfgL 2 (append (repP (n + 1)) l) r) (mkCfgL 2 l (append (repP (n + 1)) r))
reach_retF_repP
    ∀ (n : ℕ) (l r : tape), ReachesIn tm207 (2 * (n + 1)) (mkCfgL 5 (append (repP (n + 1)) l) r) (mkCfgL 2 l (append (repP (n + 1)) r))
stepBase_sound
    ∀ (s s' : BaseState) (c : ℕ), stepBase s = some (s', c) → 0 < c ∧ ReachesIn tm207 c (encodeBase s) (encodeBase s')
stepBase_reachesPlus
    {s s' : BaseState} {c : ℕ} (h : stepBase s = some (s', c)) : (encodeBase s) [tm207]⊢⁺ (encodeBase s')
entry_207
    ReachesIn tm207 1 (init []) (encodeBase ⟨.mFwdB, .nil, .tP 0 .nil⟩)
segmented_step_sound
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v): the same table started in another state.
- [verify/Eqv_v3.v, line 1935](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L1935): proved to halt together with `1RB1RF_1LC0LB_1RE0LD_1LB0RC_0RA0RC_1RE---`

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: One table, four starts: a base-3 counter of defects on a (10) background, protected by parity. Exact model, with parts proved in Rocq.
- Tracker: simulated to: 1.6e17 steps

## Used here

- DeepMind's map ran here for 905,969,663 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^33.0 steps (trusted).
