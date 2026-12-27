# What others know about 1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_HHH1RD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_HHH1RD.lean) (main at `b4d84c3`): reduction to an odometer (carry through a list of digits).
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^95,228 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsValidAcceleration` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD`.
>
> Each digit stack $S = [s_0, s_1, \dots]$ encodes unary blocks $1^{s_i + 1}$ separated by single
> zeros (`encStack`), ordered from the tape head outward. Starting from `init []`, the machine
> reaches $E(1, [], 0, [])$ in 6 raw steps, where $E(a, L, d, R)$ has state `E` reading `0` between
> `encStack (a :: L)` and `encStack (d :: R)`.
>
> ## Accelerated Transition Rules
>
> ```text
> E(a, L, 0, [])             -> drainLeft(parityMode(a + 3), L, a + 3, [0])
> E(a, L, 0, e :: R)         -> drainLeft(flipParityMode(a), L, a + e + 4, R)
> E(a, L, 2k + 1, [])        -> Halt
> E(a, L, 1, e :: R)         -> E(a + 3, L, e, R)
> E(a, L, 2(k + 1) + 1, e::R)-> E(0, 0^k ++ (a + 3) :: L, e, R)
> E(a, L, 2k + 2, [])        -> drainLeft(A, 0^k ++ (a + 3) :: L, 0, [0])
> E(a, L, 2k + 2, e :: R)    -> drainLeft(A, 0^k ++ (a + 3) :: L, e + 1, R)
>
> drainLeft sweeps L into R and bounces at L = [] via bounceBEmpty, which halts iff R collapses to a
> singleton odd digit [2k + 1].
>
> Start: E(1, [], 0, []), reached after 6 raw TM steps
> ```
>
> Restricting to the post-bounce return section $E(0, 0^k \mathbin{+\!\!+} [1], d, R)$ eliminates the
> counter $a$ and collapses the left stack $L$ to a single counter $k$, yielding a single-stack
> transition system $E_{\mathrm{HL}}(k, d, R)$ starting at $E_{\mathrm{HL}}(2, 0, [])$.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (encode start)
ab_walk_left
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft A (append ([1] ^ (2 * k)) l) r) (Cfg.headLeft A l (append ([1] ^ (2 * k)) r))
ba_walk_left
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft B (append ([1] ^ (2 * k)) l) r) (Cfg.headLeft B l (append ([1] ^ (2 * k)) r))
ed_walk_right
    (k : ℕ) (L : List ℕ) (r : tape) : ReachesStar target (Cfg.headRight E (encStack L) (append ([1] ^ (2 * k)) r)) (Cfg.headRight E (encStack (List.replicate k 0 ++ L)) r)
rule_A_nil
    (L : List ℕ) : ReachesPlus target (cfgA L []) (cfgB (bumpHead L) [])
rule_B_nil_odd
    (R : List ℕ) (k : ℕ) : ReachesPlus target (cfgB [] ((2 * k + 1) :: R)) (cfgE (List.replicate (k + 1) 0 ++ [1]) R)
rule_B_nil_even_nil
    (k : ℕ) : ReachesPlus target (cfgB [] [2 * k]) (cfgA (List.replicate (k + 1) 0 ++ [1]) [])
rule_B_zero
    (L R : List ℕ) : ReachesPlus target (cfgB (0 :: L) R) (cfgBR L (bumpHead R))
rule_B_odd
    (L R : List ℕ) (k : ℕ) : ReachesPlus target (cfgB ((2 * k + 1) :: L) R) (cfgA L ((2 * k) :: bumpHead R))
rule_B_even_succ
    (L R : List ℕ) (k : ℕ) : ReachesPlus target (cfgB ((2 * k + 2) :: L) R) (cfgB L ((2 * k + 1) :: bumpHead R))
rule_BR_nil
    (R : List ℕ) : ReachesPlus target (cfgBR [] R) (cfgE [1] R)
rule_BR_zero
    (L R : List ℕ) : ReachesPlus target (cfgBR (0 :: L) R) (cfgBR L (0 :: R))
rule_BR_odd
    (L R : List ℕ) (k : ℕ) : ReachesPlus target (cfgBR ((2 * k + 1) :: L) R) (cfgA L ((2 * k) :: 0 :: R))
rule_BR_even_succ
    (L R : List ℕ) (k : ℕ) : ReachesPlus target (cfgBR ((2 * k + 2) :: L) R) (cfgB L ((2 * k + 1) :: 0 :: R))
rule_D_nil
    (L : List ℕ) : ReachesPlus target (cfgD L []) (cfgA (bumpHead L) [])
rule_E_nil_halt
    (L : List ℕ) : ∃ cfg', ReachesStar target (cfgE L []) cfg' ∧ (step target cfg').isNone
rule_E_zero
    (L R : List ℕ) : ReachesPlus target (cfgE L (0 :: R)) (cfgD (bumpHead (bumpHead L)) R)
rule_E_odd
    (L R : List ℕ) (k : ℕ) : ReachesPlus target (cfgE L ((2 * k + 1) :: R)) (cfgE (List.replicate k 0 ++ bumpHead (bumpHead (bumpHead L))) R)
rule_E_even_succ_nil
    (L : List ℕ) (k : ℕ) : ReachesPlus target (cfgE L [2 * k + 2]) (cfgA (List.replicate (k + 1) 0 ++ bumpHead (bumpHead (bumpHead L))) [])
rule_A_zeros_all
    (L R : List ℕ) (k : ℕ) : ∀ (d : ℕ), ReachesStar target (cfgA (List.replicate k 0 ++ L) (d :: R)) (cfgA L ((d + 2 * k) :: R))
a_zeros_one_drain
    (R : List ℕ) (k d : ℕ) : ReachesPlus target (cfgA (List.replicate k 0 ++ [1]) (d :: R)) (cfgB [] ((d + 2 * k + 3) :: R))
rule_A_nil_cons
    (R : List ℕ) (d : ℕ) : ReachesPlus target (cfgA [] (d :: R)) (cfgB [] ((d + 1) :: R))
rule_A_even_cons
    (L R : List ℕ) (k d : ℕ) : ReachesPlus target (cfgA ((2 * k) :: L) (d :: R)) (cfgA L ((2 * k + d + 2) :: R))
rule_A_odd_cons
    (L R : List ℕ) (k d : ℕ) : ReachesPlus target (cfgA ((2 * k + 1) :: L) (d :: R)) (cfgB L ((2 * k + d + 3) :: R))
rule_B_nil_even_cons
    (R : List ℕ) (k e : ℕ) : ReachesPlus target (cfgB [] ((2 * k) :: e :: R)) (cfgA (List.replicate k 0 ++ [1]) ((e + 1) :: R))
rule_D_even_cons
    (L R : List ℕ) (k d : ℕ) : ReachesPlus target (cfgD ((2 * k) :: L) (d :: R)) (cfgB L ((2 * k + d + 2) :: R))
rule_D_odd_cons
    (L R : List ℕ) (k d : ℕ) : ReachesPlus target (cfgD ((2 * k + 1) :: L) (d :: R)) (cfgA L ((2 * k + d + 3) :: R))
rule_E_even_succ_cons
    (L R : List ℕ) (k e : ℕ) : ReachesPlus target (cfgE L ((2 * k + 2) :: e :: R)) (cfgA (List.replicate k 0 ++ bumpHead (bumpHead (bumpHead L))) ((e + 1) :: R))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `E> 0 0` | 1 | 1 of 1 cells wrong, 20,733 times | `rule_E_nil_halt` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m90](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m90) (3 files name this machine)

## Wiki and community tracker

- Tracker class: Bell-like.
- Newer tracker: Labelled Bell-like, but no clear Bell events up to 3e8 steps. No rule found at 1e9.
- Tracker: simulated to: 5.2e78 steps

## Used here

- DeepMind's map ran here for 57,343 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^13,352,000 steps (native).
