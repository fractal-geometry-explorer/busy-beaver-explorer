# What others know about 1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RBHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RBHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart1.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RBHHH/SolutionPart1.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart0.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RBHHH/SolutionPart0.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart2.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RBHHH/SolutionPart2.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^28.5 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Self-contained baseline module for the `E1=172` quartet (zero `BusyBeaverShared` imports,
> `public public import BusyBeaver.Defs
> public import BusyBeaver.Basic
> public import BusyBeaver.Calculi.Counter
> public import BusyBeaver.WordRunStack` only, `-DautoImplicit=false`, zero warnings, zero `sorry`).
>
> Provides:
> 1. Canonical core `tm207` (`1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---`) and target machine `tm491` (`1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---`),
>    with exact kernel-verified `TableIso` map `tableIso_207_to_491` (`sigma207To491`, `flip = false`)
>    plus `reachesIn_conj_of_tableIso` / `reachesPlus_conj_of_tableIso` /
>    `step_isNone_conj_of_tableIso` transport lemmas via `BusyBeaver.Counter`.
> 2. Parameterized finite-window stepper (`stepWin`, `multiStepWin`, `checkWin`, `checkWin_sound`)
>    for any `M : Machine (Fin 2) (Fin 6)`.
> 3. Unconditional 28-arm coalesced word-run core (`Mode`, `Side`, `BaseState`, `stepBase`,
>    `encodeSide`, `encodeBase`) with full soundness (`stepBase_sound`, `stepBase_reachesPlus`,
>    `stepBase_none`) for ALL `s : BaseState` (no `ValidState` preconditions needed).
> 4. Kernel-verified blank-tape entry proof `entry_491` showing `tm491` (`1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---`)
>    enters `Counter.conjCfg sigma207To491 false (encodeBase ⟨.mFwdB, .nil, .tP 1 .nil⟩)` in `3`
>    raw steps.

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
reachesPlus_conj_of_tableIso
    {M_tgt M_src : Machine (Fin 2) (Fin 6)} {σ : Fin 6 → Fin 6} {f : Bool} (h_iso : ∀ (q : Fin 6) (a : Fin 2), M_tgt (σ q) a = (M_src q a).map (Counter.conjOut σ f)) {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : c₁ [M_src]⊢⁺ c₂) : (Counter.conjCfg σ f c₁) [M_tgt]⊢⁺ (Counter.conjCfg σ f c₂)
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
entry_491
    ReachesIn tm491 3 (init []) (Counter.conjCfg sigma207To491 false (encodeBase ⟨.mFwdB, .nil, .tP 1 .nil⟩))
segmented_step_sound
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 22040](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L22040): proved to halt together with `1RB---_0RC0RE_1RD1RA_1LE0LD_1RB0LF_1LD0RA`
- [verify/Eqv_v3.v, line 1035](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L1035): proved to halt together with `1RB---_0RC0RE_1RD1RA_1LE0LD_1RB0LF_1LD0RE`

## Wiki and community tracker

- Tracker class: Unknown.
- Newer tracker: One table, four starts: a base-3 counter of defects on a (10) background, protected by parity. Exact model, with parts proved in Rocq.
- Tracker: simulated to: 1.5e17 steps

## Used here

- DeepMind's map ran here for 1,107,296,255 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^17.1 steps (trusted).
- DeepMind states a deeper reach (10^28.5).
