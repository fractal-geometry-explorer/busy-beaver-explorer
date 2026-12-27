# What others know about 1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1LC1LF_HHH1LD_1LE0RA_1RE1LB_1RD0LD.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/OdometerReduction/M_1RB1RF_1LC1LF_HHH1LD_1LE0RA_1RE1LB_1RD0LD.lean) (main at `b4d84c3`): reduction to an odometer (carry through a list of digits).
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^300.3 steps (7 December snapshot, method not stated).
- No runnable copy: the file proves its rules but has no step function we could extract. The rules are quoted below.

### Their description

> Formal `IsValidAcceleration` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD`.
>
> Each digit stack $S = [s_0, s_1, \dots]$ encodes unary blocks $1^{s_i + 1} 0$ outward from the tape
> head (`encStack`). Starting from `init []`, the machine reaches $EL(1, [], 1, [])$ in 5 raw steps,
> where:
> - $EL(a, L, d, R)$ has state `<E` between `encStack (a :: L)` and `encStack (d :: R)`.
> - $E_0(L, R)$ has state `E>` reading `0` between `encStack L` and `encStack (0 :: R)`.
>
> ## Accelerated Transition Rules
>
> ```text
> peelEL(0, R)           = R
> peelEL(k + 1, R)       = peelEL(k, 0 :: bumpHead (bumpHead R))
>
> runF(L, [])            = EL(a, L1, 0, [])          where (a, L1) = bumpNE L
> runF(L, [0])           = EL(a, L1, 2, [])          where (a, L1) = bumpNE L
> runF(L, 0 :: e :: R)   = EL(a, L1, 0, e :: R)      where (a, L1) = bumpNE L
> runF(L, 1 :: R)        = runF(0 :: bumpHead L, R)
> runF(L, 2 :: R)        = EL(a, L1, d, R1)
>                          where (a, L1) = bumpNE (bumpHead (bumpHead L)),
>                                (d, R1) = bumpNE (bumpHead R)
> runF(L, (d + 3) :: R)  = E0(bumpHead L, d :: R)
>
> runE0([], R)           = runF([0, 0], R)
> runE0([0], R)          = runF([0, 1, 0], R)
> runE0(0 :: a :: L, R)  = EL(a, L, 0, 1 :: R)
> runE0(1 :: L, R)       = runE0(L, 1 :: R)
> runE0((a + 2) :: L, R) = EL(a, L, 0, 1 :: R)
>
> E0(L, R)               -> runE0(L, R)
> EL(4k, [], d, R)       -> Halt
> EL(4k, [0], d, R)      -> EL(1, [], d1 + 2, R2)
> EL(4k, 0 :: b :: L, d, R) -> EL(b, L, d1 + 3, R2)
> EL(4k, [1], d, R)      -> E0([], d1 :: R2)
> EL(4k, 1 :: c :: L, d, R) -> runF(0 :: (c + 1) :: L, d1 :: R2)
> EL(4k, (b + 2) :: L, d, R) -> E0(b :: L, d1 :: R2)
>   (where R1 = peelEL(k, d :: R) and (d1, R2) = bumpNE R1)
> EL(4k + 1, L, d, R)    -> runF(L, bumpHead (bumpHead R1))
> EL(4k + 2, [], d, R)   -> E0([], bumpHead (bumpHead R1))
> EL(4k + 2, b :: L, d, R) -> EL(b, L, 0, bumpHead (bumpHead R1))
> EL(4k + 3, L, d, R)    -> E0(L, bumpHead (bumpHead R1))
>
> Start: EL(1, [], 1, []), reached after 5 raw TM steps
> ```
>
> Eliminating the auxiliary mode $E_0$ and contracting the `runF`/$E_0$ bounce loop yields a
> single-mode transition system $EL_{\mathrm{HL}}(a, L, d, R) := EL(a, L, d, R)$ starting at
> $EL_{\mathrm{HL}}(1, [], 1, [])$.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    (init []) [target]⊢* encode start
rule_F_nil
    (L : List ℕ) : (cfgF L []) [target]⊢⁺ encode (.EL (bumpNE L).1 (bumpNE L).2 0 [])
rule_F_zero_nil
    (L : List ℕ) : (cfgF L [0]) [target]⊢⁺ encode (.EL (bumpNE L).1 (bumpNE L).2 2 [])
rule_F_one
    (L R : List ℕ) : (cfgF L (1 :: R)) [target]⊢⁺ cfgF (0 :: bumpHead L) R
rule_F_two
    (L R : List ℕ) : (cfgF L (2 :: R)) [target]⊢⁺ encode (.EL (bumpNE (bumpHead (bumpHead L))).1 (bumpNE (bumpHead (bumpHead L))).2 (bumpNE (bumpHead R)).1 (bumpNE (bumpHead R)).2)
rule_F_ge3
    (L : List ℕ) (d : ℕ) (R : List ℕ) : (cfgF L ((d + 3) :: R)) [target]⊢⁺ encode (.E0 (bumpHead L) (d :: R))
reaches_runF
    ∀ (L R : List ℕ), (cfgF L R) [target]⊢⁺ encode (runF L R)
rule_E0_nil
    (R : List ℕ) : (encode (.E0 [] R)) [target]⊢⁺ cfgF [00] R
rule_E0_zero_nil
    (R : List ℕ) : (encode (.E0 [0] R)) [target]⊢⁺ cfgF [010] R
rule_E0_one
    (L R : List ℕ) : (encode (.E0 (1 :: L) R)) [target]⊢⁺ encode (.E0 L (1 :: R))
rule_E0_ge2
    (a : ℕ) (L R : List ℕ) : (encode (.E0 ((a + 2) :: L) R)) [target]⊢⁺ encode (.EL a L 0 (1 :: R))
reaches_runE0
    ∀ (L R : List ℕ), (encode (.E0 L R)) [target]⊢⁺ encode (runE0 L R)
rule_EL_add_four
    (a : ℕ) (L R : List ℕ) : (cfgEL ((a + 4) :: L) R) [target]⊢⁺ cfgEL (a :: L) (0 :: bumpHead (bumpHead R))
peel_EL_four
    (k r₀ : ℕ) (L R : List ℕ) : (cfgEL ((4 * k + r₀) :: L) R) [target]⊢* cfgEL (r₀ :: L) (peelEL k R)
halt_EL_zero_nil
    (R₁ : List ℕ) : ∃ cfg', ((cfgEL [0] R₁) [target]⊢* cfg') ∧ (step target cfg').isNone
step_EL_zero_zero_nil
    (R₁ : List ℕ) : (cfgEL [00] R₁) [target]⊢⁺ encode (.EL 1 [] ((bumpNE R₁).1 + 2) (bumpNE R₁).2)
step_EL_zero_one_nil
    (R₁ : List ℕ) : (cfgEL [01] R₁) [target]⊢⁺ encode (.E0 [] ((bumpNE R₁).1 :: (bumpNE R₁).2))
step_EL_zero_ge2
    (b : ℕ) (L' R₁ : List ℕ) : (cfgEL (0 :: (b + 2) :: L') R₁) [target]⊢⁺ encode (.E0 (b :: L') ((bumpNE R₁).1 :: (bumpNE R₁).2))
step_EL_one
    (L R₁ : List ℕ) : (cfgEL (1 :: L) R₁) [target]⊢⁺ encode (runF L (bumpHead (bumpHead R₁)))
step_EL_two_nil
    (R₁ : List ℕ) : (cfgEL [2] R₁) [target]⊢⁺ encode (.E0 [] (bumpHead (bumpHead R₁)))
step_EL_three
    (L R₁ : List ℕ) : (cfgEL (3 :: L) R₁) [target]⊢⁺ encode (.E0 L (bumpHead (bumpHead R₁)))
rule_F_zero_cons
    (L : List ℕ) (e : ℕ) (R : List ℕ) : (cfgF L (0 :: e :: R)) [target]⊢⁺ encode (.EL (bumpNE L).1 (bumpNE L).2 0 (e :: R))
rule_E0_zero_cons
    (a : ℕ) (L R : List ℕ) : (encode (.E0 (0 :: a :: L) R)) [target]⊢⁺ encode (.EL a L 0 (1 :: R))
step_EL_zero_zero_cons
    (b : ℕ) (L' R₁ : List ℕ) : (cfgEL (0 :: 0 :: b :: L') R₁) [target]⊢⁺ encode (.EL b L' ((bumpNE R₁).1 + 3) (bumpNE R₁).2)
step_EL_zero_one_cons
    (c : ℕ) (L' R₁ : List ℕ) : (cfgEL (0 :: 1 :: c :: L') R₁) [target]⊢⁺ encode (runF (0 :: (c + 1) :: L') ((bumpNE R₁).1 :: (bumpNE R₁).2))
step_EL_two_cons
    (b : ℕ) (L' R₁ : List ℕ) : (cfgEL (2 :: b :: L') R₁) [target]⊢⁺ encode (.EL b L' 0 (bumpHead (bumpHead R₁)))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 E> 1` | 2 | 1 of 2 cells wrong, 22,291 times | `halt_EL_zero_nil` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 4419](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L4419): proved to halt together with `1RB1RF_1LC1LF_---1LD_1LE0RA_1LF1LB_1RD0LD`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m188](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m188) (2 files name this machine)

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: Short lists of counters, with the main rules known. Slightly changed tapes do halt, so a proof has to use what the real run keeps.
- Tracker: simulated to: 1.4e79 steps

## Used here

- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^909.9 steps (trusted).
