# What others know about 1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LDHHH_0RC0RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LDHHH_0RC0RD.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart1.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LDHHH_0RC0RD/SolutionPart1.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart0.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LDHHH_0RC0RD/SolutionPart0.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- [SolutionPart2.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LDHHH_0RC0RD/SolutionPart2.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^209.5 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their proved rules, read as a rewriting system (rules we could not turn into code are left out). The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Conforms strictly to `SPEC.md §5` (Star-Topology Root Interface Contract) for `E1=31`:
> - Anchor `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD` / `1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB`: `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD` (`tm31`, `start31`, 3 raw steps)
> - Sibling `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---` / `1RB1RB_0LC0RE_1LD1LB_1RE1LF_1RC0RA_1LC---`: `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---` (`tm143`, `start143`, 1 raw step)
> - Sibling `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` / `1RB0LE_0RC---_1RD0LA_1RE0RA_0LF1LD_1LC1RF`: `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` (`tm247`, `start247`, 1 raw step)
> - Sibling `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` / `1RB1RF_1RC1RA_1LD0LA_---0LE_0LF1LE_0RA0LC`: `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` (`tm287`, `start287`, 2 raw steps)
>
> Exports (zero `sorry`, zero `native_decide`, zero warnings under `-DautoImplicit=false`):
> 1. Exact transition tables `tm31`, `tm143`, `tm247`, `tm287` and exact `12/12` E1 conjugations.
> 2. Exact 3-mode segmented transducer `stepSeg31` with unique doorway `isDoor31`.
> 3. Direct `ListBlank` encoding `enc31` and exact raw-TM soundness (`stepSeg31_sound`, `stepSeg31_halt`,
>    `tm31_entry`, `tm143_entry`, `tm247_entry`, `tm287_entry`, `iterSeg31_sound`).
> 4. Global `R`-oblivious 30-state left-tape DFA theorem `raw_left_noFactor_00001`.
> 5. `∀ P` left-oblivious pulse/sweep bridges (`sweep_mAR_23`, `sweep_mAL_f2`, `sweep_mAL_fd`,
>    `rawPulse_11`, `rawPulse_13`, `rawPulse_10`, `rawPulse_03`, `rawPulse_21`, `rawPulse_5`,
>    `turnaroundWrap`).
> 6. Invariant (`isNotHalt_{31,143,247,287}_of_seg_invariant`) and `SafeBudget.safe` closing bridges.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_s0
    ∃ s₀ : SegState, ValidSeg s₀ ∧ ReachesPlus target_tm (init []) (evalCfg s₀)
reachesStar_of_stepSeg31
    {s s' : SegState31} {dt : ℕ} (hs : stepSeg31 s = some (s', dt)) : ReachesStar tm31 (enc31 s) (enc31 s')
unwind_false_even
    (q r : ℕ) (Ps : List PElem31) (Z : List ℕ) : ReachesStar tm31 (enc31 ⟨.mAL, (false, 2 * q + r) :: Ps, Z⟩) (enc31 ⟨.mAL, (false, r) :: Ps, List.replicate q 1 ++ Z⟩)
alF_odd_step
    (d : ℕ) (hd : 3 ≤ d) (hodd : d % 2 ≠ 0) (Pbot : List PElem31) (W : List ℕ) : ReachesStar tm31 (enc31 ⟨.mAL, (false, d) :: Pbot, W⟩) (enc31 ⟨.mAL, addOnes3 Pbot, push0Z (push0Z (List.replicate (d / 2 - 1) 1 ++ W))⟩)
alF_even_step
    (d : ℕ) (hev : d % 2 = 0) (Pbot : List PElem31) (W : List ℕ) : ReachesStar tm31 (enc31 ⟨.mAL, (false, d) :: Pbot, W⟩) (enc31 ⟨.mAL, Pbot, push0Z (push0Z (List.replicate (d / 2) 1 ++ W))⟩)
ms_R
    {q q' : Fin 6} {hd w : Fin 2} {l r : tape} {n : ℕ} {cf : Cfg (Fin 2) (Fin 6)} (htr : tm31 q hd = some (some q', Stmt.write w Dir.right)) (hrest : multiStep tm31 ⟨some q', ⟨r.head, ListBlank.cons w l, r.tail⟩⟩ n = some cf) : multiStep tm31 ⟨some q, ⟨hd, l, r⟩⟩ (n + 1) = some cf
ms_L
    {q q' : Fin 6} {hd w : Fin 2} {l r : tape} {n : ℕ} {cf : Cfg (Fin 2) (Fin 6)} (htr : tm31 q hd = some (some q', Stmt.write w Dir.left)) (hrest : multiStep tm31 ⟨some q', ⟨l.head, l.tail, ListBlank.cons w r⟩⟩ n = some cf) : multiStep tm31 ⟨some q, ⟨hd, l, r⟩⟩ (n + 1) = some cf
ms_R_def
    {q q' : Fin 6} {hd w : Fin 2} {l : tape} {n : ℕ} {cf : Cfg (Fin 2) (Fin 6)} (htr : tm31 q hd = some (some q', Stmt.write w Dir.right)) (hrest : multiStep tm31 ⟨some q', ⟨0, ListBlank.cons w l, default⟩⟩ n = some cf) : multiStep tm31 ⟨some q, ⟨hd, l, default⟩⟩ (n + 1) = some cf
a0_nil
    (L₀ : tape) : multiStep tm31 ⟨some 0, ⟨0, L₀, default⟩⟩ 3 = some ⟨some 0, ⟨1, ListBlank.cons 1 L₀, ListBlank.cons 1 default⟩⟩
a0_0_nil
    (L₀ : tape) : multiStep tm31 ⟨some 0, ⟨0, L₀, ListBlank.cons 1 default⟩⟩ 3 = some ⟨some 0, ⟨0, ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 1 L₀)), default⟩⟩
a0_0_0
    (L₀ : tape) (Zs : List ℕ) : multiStep tm31 ⟨some 0, ⟨0, L₀, ListBlank.cons 1 (ListBlank.cons 1 (encZ31 Zs))⟩⟩ 3 = some ⟨some 3, ⟨(encZ31 Zs).head, ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 1 L₀)), (encZ31 Zs).tail⟩⟩
a0_0_succ
    (L₀ : tape) (k : ℕ) (Zs : List ℕ) : multiStep tm31 ⟨some 0, ⟨0, L₀, ListBlank.cons 1 (ListBlank.cons 0 (encZ31 (k :: Zs)))⟩⟩ 3 = some ⟨some 0, ⟨(encZ31 (k :: Zs)).head, ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 1 L₀)), (encZ31 (k :: Zs)).tail⟩⟩
a0_1_nil
    (L₀ : tape) : multiStep tm31 ⟨some 0, ⟨0, L₀, ListBlank.cons 0 (ListBlank.cons 1 default)⟩⟩ 4 = some ⟨some 0, ⟨0, ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 L₀))), default⟩⟩
a0_1_0
    (L₀ : tape) (Zs : List ℕ) : multiStep tm31 ⟨some 0, ⟨0, L₀, ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1 (encZ31 Zs)))⟩⟩ 4 = some ⟨some 3, ⟨(encZ31 Zs).head, ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 L₀))), (encZ31 Zs).tail⟩⟩
a0_1_succ
    (L₀ : tape) (k : ℕ) (Zs : List ℕ) : multiStep tm31 ⟨some 0, ⟨0, L₀, ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 0 (encZ31 (k :: Zs))))⟩⟩ 4 = some ⟨some 0, ⟨(encZ31 (k :: Zs)).head, ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 L₀))), (encZ31 (k :: Zs)).tail⟩⟩
a0_ge2
    (L₀ : tape) (k : ℕ) (Zs : List ℕ) : multiStep tm31 ⟨some 0, ⟨0, L₀, ListBlank.cons 0 (ListBlank.cons 0 (encZ31 (k :: Zs)))⟩⟩ 3 = some ⟨some 0, ⟨1, ListBlank.cons 1 L₀, ListBlank.cons 1 (encZ31 (k :: Zs))⟩⟩
a1_push00
    (P : List PElem31) (Z : List ℕ) : multiStep tm31 ⟨some 0, ⟨1, encP31 P, encZ31 Z⟩⟩ 2 = some (enc31 ⟨.mAL, P, push0Z (push0Z Z)⟩)
a1_f1_prefix
    (Ps : List PElem31) (Z : List ℕ) : multiStep tm31 ⟨some 0, ⟨1, ListBlank.cons 1 (encP31 Ps), encZ31 Z⟩⟩ 4 = some ⟨some 0, ⟨0, encPTail31 Ps, ListBlank.cons 0 (ListBlank.cons 1 (encZ31 Z))⟩⟩
d1_e0_d0_def
    (P : List PElem31) : multiStep tm31 ⟨some 3, ⟨1, encP31 P, default⟩⟩ 3 = some ⟨some 0, ⟨0, encPTail31 P, ListBlank.cons 0 (ListBlank.cons 1 default)⟩⟩
stepSeg31_sound
    (s s' : SegState31) (dt : ℕ) (h : stepSeg31 s = some (s', dt)) : 0 < dt ∧ multiStep tm31 (enc31 s) dt = some (enc31 s')
stepSeg31_reachesPlus
    {s s' : SegState31} {dt : ℕ} (h : stepSeg31 s = some (s', dt)) : ReachesPlus tm31 (enc31 s) (enc31 s')
stepSeg31_halt
    (s : SegState31) (h : stepSeg31 s = none) : ∃ cfg', multiStep tm31 (enc31 s) 1 = some cfg' ∧ step tm31 cfg' = none
tm287_entry
    multiStep tm287 (init []) 2 = some (enc287 start287)
iterSeg31_sound
    {m c : ℕ} {s₁ s₂ : SegState31} (h : iterSeg31 m s₁ = some (s₂, c)) : multiStep tm31 (enc31 s₁) c = some (enc31 s₂)
reachesPlus_pullback
    {M : Machine (Fin 2) (Fin 6)} (mapC unmapC : Cfg (Fin 2) (Fin 6) → Cfg (Fin 2) (Fin 6)) (h_mu : ∀ c, mapC (unmapC c) = c) (h_um : ∀ c, unmapC (mapC c) = c) (h_iso : ∀ c, (step M c).map mapC = step tm31 (mapC c)) {c₁ c₂ : Cfg (Fin 2) (Fin 6)} (h : ReachesPlus tm31 c₁ c₂) : ReachesPlus M (unmapC c₁) (unmapC c₂)
step_to_reachesPlus
    {c1 c2 : Cfg (Fin 2) (Fin 6)} (h : step tm31 c1 = some c2) : ReachesPlus tm31 c1 c2
tm31_r_0_0
    (L R : tape) : ReachesPlus tm31 (mkCfgR 0 L (ListBlank.cons 0 R)) (mkCfgR 1 (ListBlank.cons 1 L) R)
tm31_l_0_1
    (L R : tape) : ReachesPlus tm31 (mkCfgR 0 L (ListBlank.cons 1 R)) (mkCfgL 3 L (ListBlank.cons 0 R))
tm31_r_1_0
    (L R : tape) : ReachesPlus tm31 (mkCfgR 1 L (ListBlank.cons 0 R)) (mkCfgR 2 (ListBlank.cons 1 L) R)
tm31_r_1_1
    (L R : tape) : ReachesPlus tm31 (mkCfgR 1 L (ListBlank.cons 1 R)) (mkCfgR 5 (ListBlank.cons 0 L) R)
tm31_l_2_0
    (L R : tape) : ReachesPlus tm31 (mkCfgR 2 L (ListBlank.cons 0 R)) (mkCfgL 0 L (ListBlank.cons 1 R))
tm31_r_2_1
    (L R : tape) : ReachesPlus tm31 (mkCfgR 2 L (ListBlank.cons 1 R)) (mkCfgR 5 (ListBlank.cons 1 L) R)
tm31_l_3_0
    (L R : tape) : ReachesPlus tm31 (mkCfgR 3 L (ListBlank.cons 0 R)) (mkCfgL 0 L (ListBlank.cons 0 R))
tm31_r_3_1
    (L R : tape) : ReachesPlus tm31 (mkCfgR 3 L (ListBlank.cons 1 R)) (mkCfgR 4 (ListBlank.cons 0 L) R)
tm31_l_4_0
    (L R : tape) : ReachesPlus tm31 (mkCfgR 4 L (ListBlank.cons 0 R)) (mkCfgL 3 L (ListBlank.cons 1 R))
tm31_r_5_0
    (L R : tape) : ReachesPlus tm31 (mkCfgR 5 L (ListBlank.cons 0 R)) (mkCfgR 0 (ListBlank.cons 0 L) R)
tm31_r_5_1
    (L R : tape) : ReachesPlus tm31 (mkCfgR 5 L (ListBlank.cons 1 R)) (mkCfgR 3 (ListBlank.cons 0 L) R)
tm31L_r_0_0
    (L R : tape) : ReachesPlus tm31 (mkCfgL 0 (ListBlank.cons 0 L) R) (mkCfgR 1 (ListBlank.cons 1 L) R)
tm31L_l_0_1
    (L R : tape) : ReachesPlus tm31 (mkCfgL 0 (ListBlank.cons 1 L) R) (mkCfgL 3 L (ListBlank.cons 0 R))
tm31L_l_3_0
    (L R : tape) : ReachesPlus tm31 (mkCfgL 3 (ListBlank.cons 0 L) R) (mkCfgL 0 L (ListBlank.cons 0 R))
tm31L_r_3_1
    (L R : tape) : ReachesPlus tm31 (mkCfgL 3 (ListBlank.cons 1 L) R) (mkCfgR 4 (ListBlank.cons 0 L) R)
start_next_0
    (R0 Rfin : tape) : RightRound (gbRounds .s2) R0 Rfin → ReachesPlus tm31 (mkCfgL 0 default R0) (mkCfgL 0 default (pushBits [00] Rfin))
start_next_1
    (R0 Rfin : tape) : RightRound (gbRounds .s22) R0 Rfin → ReachesPlus tm31 (mkCfgL 0 default R0) (mkCfgL 0 default (pushBits [0001] Rfin))
start_next_2
    (R0 Rfin : tape) : RightRound (gbRounds .s23) R0 Rfin → ReachesPlus tm31 (mkCfgL 0 default R0) (mkCfgL 0 default (pushBits [000] Rfin))
gbStart_step
    {w : List (Fin 2)} (h : GBRunFromStart w .s0) : EmpRReachableGB (mkCfgL 0 default (pushBits w default)) ∨ ∃ w', GBounceRel w w' ∧ ReachesPlus tm31 (mkCfgL 0 default (pushBits w default)) (mkCfgL 0 default (pushBits w' default))
gb_total_step
    (p : List (Fin 2)) : EmpRReachableGB (mkCfgL 0 default (pushBits (p ++ [1]) default)) ∨ ∃ w', GBounceRel (p ++ [1]) w' ∧ ReachesPlus tm31 (mkCfgL 0 default (pushBits (p ++ [1]) default)) (mkCfgL 0 default (pushBits w' default))
reachesPlus_trans_star
    {c1 c2 c3 : Cfg (Fin 2) (Fin 6)} (h1 : ReachesPlus tm31 c1 c2) (h2 : ReachesStar tm31 c2 c3) : ReachesPlus tm31 c1 c3
sweep_mAL_to_empR
    (P : List PElem31) (b : Bool) (d : ℕ) (Z : List ℕ) : (∃ m P', ReachesStar tm31 (enc31 ⟨.mAL, (b, d) :: P, Z⟩) (enc31 ⟨m, P', []⟩)) ∨ (∃ cfg', ReachesStar tm31 (enc31 ⟨.mAL, (b, d) :: P, Z⟩) cfg' ∧ step tm31 cfg' = none)
segmented_step_sound
    (m : Mode31) (P : List PElem31) : ∃ cfg', ReachesPlus target_tm (enc287 ⟨m, P, []⟩) cfg' ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
ms_R_cons
    {q q' : Fin 6} {hd w b : Fin 2} {l r : tape} {n : ℕ} {cf : Cfg (Fin 2) (Fin 6)} (htr : tm31 q hd = some (some q', Stmt.write w Dir.right)) (hrest : multiStep tm31 ⟨some q', ⟨b, ListBlank.cons w l, r⟩⟩ n = some cf) : multiStep tm31 ⟨some q, ⟨hd, l, ListBlank.cons b r⟩⟩ (n + 1) = some cf
ms_L_cons
    {q q' : Fin 6} {hd w b : Fin 2} {l r : tape} {n : ℕ} {cf : Cfg (Fin 2) (Fin 6)} (htr : tm31 q hd = some (some q', Stmt.write w Dir.left)) (hrest : multiStep tm31 ⟨some q', ⟨b, l, ListBlank.cons w r⟩⟩ n = some cf) : multiStep tm31 ⟨some q, ⟨hd, ListBlank.cons b l, r⟩⟩ (n + 1) = some cf
d1_e0_d0_cons0
    (P : List PElem31) (R : tape) : multiStep tm31 ⟨some 3, ⟨1, encP31 P, ListBlank.cons 0 R⟩⟩ 3 = some ⟨some 0, ⟨0, encPTail31 P, ListBlank.cons 0 (ListBlank.cons 1 R)⟩⟩
segmented_system_closed
    (s : SegState) (hv : ValidSeg s) : ∃ cfg', ReachesPlus target_tm (evalCfg s) cfg' ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 2.0e17 steps

## Used here

- DeepMind's map ran here for 704,643,071 macro steps (60 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^2,000 steps (trusted).
