# What others know about 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LAHHH.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^76.2 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `HasStackReduction` proof for `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---`,
> a 1-mode (`mC`) symmetric `(3, 3)`-separator zero-digit pair-stack (`dSym = 0, sSym = 1`)
> verified via balanced `Nat.ble` lookup trees. Canonical anchor of the 3-machine E1
> cluster with `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---` and
> `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_stack_system
    ∃ (m_g : StackMode) (L_g R_g : List (StackTuple 2)), ReachesPlus target_tm (init []) (evalStackCfg m_g L_g R_g) ∧ 3 ≤ L_g.length + R_g.length ∧ (∃ x ∈ L_g ++ R_g, 1 ≤ x.1)
ExitL.run
    {n q r q' r'} (h : ExitL n q r q' r') (L : zB) : multiStep cm ⟨some q, ⟨r.head, L, r.tail⟩⟩ n = some ⟨some q', ⟨L.head, L.tail, r'⟩⟩
escape_left_list
    (xs : List (Fin 2)) : ∀ (q : Fin 6) (a : Fin 2) (R : zB), (∃ n c', multiStep cm ⟨some q, ⟨a, mkLB xs, R⟩⟩ n = some c' ∧ (step cm c').isNone) ∨ (∃ n q' R', n ≥ xs.length + 1 ∧ multiStep cm ⟨some q, ⟨a, mkLB xs, R⟩⟩ n = some ⟨some q', ⟨0, default, R'⟩⟩)
ExitR.run
    {n q l q' l'} (h : ExitR n q l q' l') (R : zB) : multiStep cm ⟨some q, ⟨l.head, l.tail, R⟩⟩ n = some ⟨some q', ⟨R.head, l', R.tail⟩⟩
escape_right_list
    (xs : List (Fin 2)) : ∀ (q : Fin 6) (a : Fin 2) (L : zB), (∃ n c', multiStep cm ⟨some q, ⟨a, L, mkLB xs⟩⟩ n = some c' ∧ (step cm c').isNone) ∨ (∃ n q' L', n ≥ xs.length + 1 ∧ q'.val ≤ 2 ∧ multiStep cm ⟨some q, ⟨a, L, mkLB xs⟩⟩ n = some ⟨some q', ⟨0, L', default⟩⟩)
stack_transfer
    (∃ (m m' : StackMode) (x : StackTuple 2) (g : StackTuple 2 → StackTuple 2) (f : List (StackTuple 2) → List (StackTuple 2)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m (x :: z :: L) R) (evalStackCfg m' (g z :: L) (f R))) ∨ (∃ (m m' : StackMode) (x : StackTuple 2) (g : StackTuple 2 → StackTuple 2) (f : List (StackTuple 2) → List (StackTuple 2)), (∀ s, s.length ≤ (f s).length) ∧ ∀ z L R, ReachesPlus target_tm (evalStackCfg m L (x :: z :: R)) (evalStackCfg m' (f L) (g z :: R)))
runListCfg_sound
    (n : ℕ) (s s' : Option (Fin 6) × Fin 2 × List (Fin 2) × List (Fin 2)) (h : runListCfg n s = some s') : multiStep target_tm (toCfg s) n = some (toCfg s')
canon_stack_closed
    (m : StackMode) (L R : List (ℕ × ℕ)) : ∃ cfg', ReachesPlus cm (evalCanonCfg m L R) cfg' ∧ ((∃ m' L' R', cfg' = evalCanonCfg m' L' R') ∨ (step cm cfg').isNone)
stack_system_closed
    (cfg : Cfg (Fin 2) (Fin 6)) (h : IsInStackSystem cfg) : ∃ cfg', ReachesPlus target_tm cfg cfg' ∧ (IsInStackSystem cfg' ∨ (step target_tm cfg').isNone)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 1590](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L1590): proved to halt together with `1RB1LF_1RC0RD_1LD0LE_1RB0LC_1LA0RB_0LD---`

## Wiki and community tracker

- Tracker class: Chaotic Bell Class 3.
- Tracker note: Part of Category 3
- Newer tracker: Two arrays of balanced-ternary codes that must avoid bad values. Relaxed versions of the rules do halt, so a proof has to use the exact rules.
- Tracker: simulated to: 1.5e14 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^10.4 steps (trusted).
- DeepMind states a deeper reach (10^76.2).
