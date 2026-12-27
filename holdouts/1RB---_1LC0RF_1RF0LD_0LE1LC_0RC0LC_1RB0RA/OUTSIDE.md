# What others know about 1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RBHHH_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^1.1 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA`.
>
> In the **Halving Tower (2-Adic Stack)** family, the tape stores runs of `0`s (`mainDigit = 0`)
> separated by `1`-blocks of lengths `{1, 2, 3}` on the left (`b mod 3`) and `{1, 2}` on the right
> (`b mod 2`). The proof certifies closure across 3 modes (`MA`, `MF`, `MD`) via generalized
> configurations `encGen`/`cfgGen` and a well-founded `P_new` / `Exc2Lt` drain argument.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (ℕ × ℕ)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
gstep_MA_sound
    (gL GR : List (ℕ × ℕ)) : match gstep .MA gL GR with | none => HaltsFrom (cfgGen .MA gL GR) | some (m', gL', GR') => (cfgGen .MA gL GR) [target_tm]⊢⁺ cfgGen m' gL' GR'
gstep_MF_sound
    (gL GR : List (ℕ × ℕ)) : match gstep .MF gL GR with | none => HaltsFrom (cfgGen .MF gL GR) | some (m', gL', GR') => (cfgGen .MF gL GR) [target_tm]⊢⁺ cfgGen m' gL' GR'
gstep_MD_base_nil
    (GR : List (ℕ × ℕ)) : match gstep .MD [] GR with | none => HaltsFrom (cfgGen .MD [] GR) | some (m', gL', GR') => (cfgGen .MD [] GR) [target_tm]⊢⁺ cfgGen m' gL' GR'
gstep_MD_sound
    (gL GR : List (ℕ × ℕ)) : match gstep .MD gL GR with | none => HaltsFrom (cfgGen .MD gL GR) | some (m', gL', GR') => (cfgGen .MD gL GR) [target_tm]⊢⁺ cfgGen m' gL' GR'
gstep_sound
    (m : StackMode) (gL GR : List (ℕ × ℕ)) : match gstep m gL GR with | none => HaltsFrom (cfgGen m gL GR) | some (m', gL', GR') => (cfgGen m gL GR) [target_tm]⊢⁺ cfgGen m' gL' GR'
md_sweep_sound
    (gL GR : List (ℕ × ℕ)) : match md_sweep gL GR with | none => HaltsFrom (cfgGen .MD gL GR) | some (m', gL', GR') => (m' = .MA ∨ m' = .MF) ∧ ((cfgGen .MD gL GR) [target_tm]⊢⁺ cfgGen m' gL' GR')
stack_transfer
    (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : ℕ × ℕ) (g : ℕ × ℕ → ℕ × ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
gstep_AM_sound
    {m : StackMode} (hm : IsAM m) (gL GR : List (ℕ × ℕ)) : match gstep_AM gL GR with | none => HaltsFrom (cfgGen m gL GR) | some (m', gL', GR') => (cfgGen m gL GR) [target_tm]⊢⁺ cfgGen m' gL' GR'
peel_pairs_star
    (r : ℕ) (gL GR : List (ℕ × ℕ)) : (cfgGen .MD (List.replicate (2 * r) (0, 0) ++ gL) GR) [target_tm]⊢* cfgGen .MD gL (List.replicate (2 * r) (0, 0) ++ GR)
peel_01_star
    (k : ℕ) (H : List (ℕ × ℕ)) (d w : ℕ) (GR : List (ℕ × ℕ)) : (cfgGen .MD (List.replicate k (0, 1) ++ H) ((d, w) :: GR)) [target_tm]⊢* cfgGen .MD H ((d + 3 * k, w) :: GR)
drain_iter
    {bound : List (ℕ × ℕ)} (ih : ∀ L', Exc2Lt L' bound → DrainSpec L' ∧ W2Halts L') (q r w : ℕ) : ∀ (m : StackMode) (L : List (ℕ × ℕ)), IsAM m → P_new L + q ≤ P_new bound → (∀ GR, HaltsFrom (cfgGen m L ((2 * q + r, w) :: GR))) ∨ ∃ m' L', IsAM m' ∧ (q = 0 → L' = L) ∧ (q > 0 → P_new L' ≤ P_new L + q ∧ P_new ((0, 0) :: L') ≤ P_new L + q) ∧ P_new L' ≤ P_new L + q ∧ ∀ GR, (cfgGen m L ((2 * q + r, w) :: GR)) [target_tm]⊢* cfgGen m' L' ((r, w) :: GR)
step_01_00_pair
    {bound H : List (ℕ × ℕ)} (ih : ∀ L', Exc2Lt L' bound → DrainSpec L' ∧ W2Halts L') (hhead : H.head? = some (0, 0)) (h_exc : ∀ X, Exc2Lt X ((0, 1) :: H) → Exc2Lt X bound) : (∀ w GR, HaltsFrom (cfgGen .MD ((0, 1) :: H) ((0, w) :: GR))) ∨ ∃ m2 L2, IsAM m2 ∧ Exc2Lt L2 ((0, 1) :: H) ∧ (sum_m L2 ≤ sum_m ((0, 1) :: H)) ∧ (sum_m L2 = sum_m ((0, 1) :: H) → P_new L2 ≤ 2 * sum_m L2 ∧ LexLt (ptsZ L2) (ptsZ ((0, 1) :: H))) ∧ (sum_m L2 + 1 = sum_m ((0, 1) :: H) → P_new L2 = 2 * sum_m L2 + 1 → LexLt (ptsZ L2) (ptsZ H) ∨ (ptsZ L2 = ptsZ H ∧ new_ptZ L2 < zerosL H)) ∧ ∀ w GR, (cfgGen .MD ((0, 1) :: H) ((0, w) :: GR)) [target_tm]⊢⁺ cfgGen m2 L2 ((1, w) :: GR)
step_m2_prep
    {bound G : List (ℕ × ℕ)} (ih : ∀ L', Exc2Lt L' bound → DrainSpec L' ∧ W2Halts L') (m0 : ℕ) (hPG : 2 * sum_m G + 2 < P_new bound) : (∀ d w GR, HaltsFrom (cfgGen .MD ((0, m0 + 2) :: G) ((d, w) :: GR))) ∨ ∃ m1 L1, IsAM m1 ∧ P_new L1 ≤ 2 * sum_m G + 2 ∧ P_new ((0, 0) :: L1) ≤ 2 * sum_m G + 2 ∧ ∀ d w GR, (cfgGen .MD ((0, m0 + 2) :: G) ((d, w) :: GR)) [target_tm]⊢⁺ cfgGen m1 L1 ((d + 3, w) :: GR)
reachesPlus_of_stepPlus_reachesStackOrHalts
    {c1 c2 : Cfg (Fin 2) (Fin 6)} (h : c1 [target_tm]⊢⁺ c2) (hr : ReachesStackOrHalts c2) : ∃ cfg', ReachesPlus target_tm c1 cfg' ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
reachesPlus_of_halts
    {c : Cfg (Fin 2) (Fin 6)} (h : HaltsFrom c) : ∃ cfg', ReachesPlus target_tm c cfg' ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
reachesPlus_of_stepPlus_sys
    {c1 c2 : Cfg (Fin 2) (Fin 6)} (h : c1 [target_tm]⊢⁺ c2) (hsys : IsInStackSystem c2) : ∃ cfg', ReachesPlus target_tm c1 cfg' ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
consume_zeros_ex
    {m : StackMode} (hm : IsAM m) (n : ℕ) (gL GR : List (ℕ × ℕ)) : ∃ m', IsAM m' ∧ (cfgGen m gL (List.replicate n (0, 0) ++ GR)) [target_tm]⊢* cfgGen m' (List.replicate n (0, 0) ++ gL) GR
consume_zeros_MF
    (k : ℕ) (G0 GR0 : List (ℕ × ℕ)) : (cfgGen .MF G0 (List.replicate k (0, 0) ++ GR0)) [target_tm]⊢* cfgGen .MF (List.replicate k (0, 0) ++ G0) GR0
consume_zeros_succ
    {m : StackMode} (hm : IsAM m) (k : ℕ) (G0 GR0 : List (ℕ × ℕ)) : (cfgGen m G0 (List.replicate (k + 1) (0, 0) ++ GR0)) [target_tm]⊢⁺ cfgGen .MF (List.replicate (k + 1) (0, 0) ++ G0) GR0
consume_one_10
    {bound L : List (ℕ × ℕ)} {m : StackMode} (ih : ∀ L', Exc2Lt L' bound → DrainSpec L' ∧ W2Halts L') (hm : IsAM m) (hlt : Exc2Lt L bound) : (∀ GR, HaltsFrom (cfgGen m L ((1, 0) :: GR))) ∨ ∃ m' L_out, IsAM m' ∧ (P_new L = 2 * sum_m L + 1 → sum_m L_out = sum_m L + 1 ∧ ptsZ L_out = ptsZ L ++ [new_ptZ L]) ∧ (P_new L ≤ 2 * sum_m L → sum_m L_out ≤ sum_m L ∧ (sum_m L_out = sum_m L → LexLe (ptsZ L_out) (ptsZ L))) ∧ ∀ GR, (cfgGen m L ((1, 0) :: GR)) [target_tm]⊢⁺ cfgGen m' L_out GR
stack_AM_closed
    {m : StackMode} (hm : IsAM m) {gL GR : List (ℕ × ℕ)} (hL : AllSep3 gL) (hR : AllSep2 GR) : ∃ cfg', ReachesPlus target_tm (cfgGen m gL GR) cfg' ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
stack_system_closed
    ∀ cfg, IsInStackSystem cfg → ∃ cfg', ReachesPlus target_tm cfg cfg' ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 1300](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L1300): proved to halt together with `1RB0RF_1LC0RA_1RA0LD_0LE1LC_0RC0LC_1RB---`
- [verify/Eqv_v3.v, line 9531](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L9531): proved to halt together with `1RB1RF_1LC0RA_1RA0LD_0LE0RF_0RC0LC_0LB---`

## Wiki and community tracker

- Tracker class: Unknown.
- Tracker note: Possible bouncer with high params
- Newer tracker: A list of digits between periodic blocks.
- Tracker: simulated to: 2.0e14 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^13.0 steps (trusted).
