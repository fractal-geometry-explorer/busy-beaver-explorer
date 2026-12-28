# What others know about 1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_HHH1RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_HHH1RA.lean) (main at `b4d84c3`): reduction to an odometer (carry through a list of digits).
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^7,486 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsValidAcceleration` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA`.
>
> Each digit stack $S = [s_0, s_1, \dots]$ encodes unary blocks $1^{s_i + 1}$ separated by single
> zeros (`encStack`), ordered from the tape head outward. Starting from `init []`, the machine
> reaches $E(0, [0])$ in 4 raw steps, where $E(d, R)$ has state `E` reading `0` between the blank
> left tape and `encStack (d :: R)`.
>
> ## Accelerated Transition Rules
>
> ```text
> scanE(ks, 2k + 1, [])     = Halt
> scanE([], 2k, [])         = E(1, 0^(k + 1))
> scanE(j2 :: ks, 2k, [])   = drainOddB(ks, 2 * j2 + 5, 0^k)
> scanE(ks, 2k + 1, e :: R) = scanE(k :: ks, e, R)
> scanE(ks, 2k, e :: R)     = drainOddB(ks, 2k + e + 2, R)
>
> drainOddB([], d, R)                   = E(d + 2, R)
> drainOddB([j], d, R)                  = E(1, 0^j ++ (d + 1) :: R)
> drainOddB(0 :: j2 :: ks, d, R)        = drainOddB(ks, 2 * j2 + d + 6, R)
> drainOddB((j1 + 1) :: j2 :: ks, d, R) = drainOddB(ks, 2 * j2 + 5, 0^j1 ++ (d + 1) :: R)
>
> E(d, R) -> scanE([], d, R)
>
> Start: E(0, [0]), reached after 4 raw TM steps
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (encode start)
b_walk_left
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft B (append ([1] ^ k) l) r) (Cfg.headLeft B l (append ([1] ^ k) r))
cd_walk_left
    (k : ℕ) (l : tape) (R : List ℕ) : ReachesStar target (Cfg.headLeft C (append ([1] ^ (2 * k)) l) (encStack R)) (Cfg.headLeft C l (encStack (List.replicate k 0 ++ R)))
ae_walk_right
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight E l (append ([1] ^ (2 * k)) r)) (Cfg.headRight E (append ([1] ^ (2 * k)) l) r)
ea_walk_right
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A l (append ([1] ^ (2 * k)) r)) (Cfg.headRight A (append ([1] ^ (2 * k)) l) r)
rule_A_nil
    (L : List ℕ) : ReachesPlus target (cfgA L []) (cfgB (bumpHead L) [])
rule_B_nil
    (R : List ℕ) : ReachesPlus target (cfgB [] R) (cfgC [] (bumpHead R))
rule_B_odd
    (L R : List ℕ) (k : ℕ) : ReachesPlus target (cfgB ((2 * k + 1) :: L) R) (cfgC L (List.replicate (k + 1) 0 ++ bumpHead R))
rule_C_nil
    (R : List ℕ) : ReachesPlus target (cfgC [] R) (cfgE [] (bumpHead R))
rule_E_even
    (L R : List ℕ) (k : ℕ) : ReachesPlus target (cfgE L ((2 * k) :: R)) (cfgA ((2 * k) :: L) R)
rule_E_odd
    (L R : List ℕ) (k : ℕ) : ReachesPlus target (cfgE L ((2 * k + 1) :: R)) (cfgE ((2 * k + 1) :: L) R)
step_drainOddB
    ∀ (n : ℕ) (ks : List ℕ), ks.length ≤ n → ∀ (d : ℕ) (R : List ℕ), ReachesPlus target (cfgB (encOdds ks) (d :: R)) (encode (drainOddB ks d R))
step_drainOddB_all
    (ks : List ℕ) (d : ℕ) (R : List ℕ) : ReachesPlus target (cfgB (encOdds ks) (d :: R)) (encode (drainOddB ks d R))
step_scanE
    (R : List ℕ) : ∀ (ks : List ℕ) (d : ℕ), match scanE ks d R with | some s' => ReachesPlus target (cfgE (encOdds ks) (d :: R)) (encode s') | none => ∃ cfg', ReachesStar target (cfgE (encOdds ks) (d :: R)) cfg' ∧ (step target cfg').isNone
rule_A_cons_cons
    (L R : List ℕ) (a d : ℕ) : ReachesPlus target (cfgA (a :: L) (d :: R)) (cfgB L ((a + d + 2) :: R))
rule_C_cons_zero
    (L R : List ℕ) (a : ℕ) : ReachesPlus target (cfgC (a :: L) (0 :: R)) (cfgA ((a + 2) :: L) R)
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v4.v, line 1089](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v4.v#L1089): proved to halt together with `1LB1LE_1RC1RB_1RE0RD_1LA1RC_0LF1LA_---1LA`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m104](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m104) (3 files name this machine)

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: Labelled Bell-like, but no clear Bell events up to 3e8 steps. No rule found at 1e9.
- Tracker: simulated to: 6.6e78 steps

## Used here

- DeepMind's map ran here for 96,468,991 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^100,000,000 steps (native).
