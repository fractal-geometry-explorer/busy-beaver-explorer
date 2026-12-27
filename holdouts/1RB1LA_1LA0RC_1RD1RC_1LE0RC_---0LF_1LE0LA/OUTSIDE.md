# What others know about 1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LA_1LA0RC_1RD1RC_1LE0RC_HHH0LF_1LE0LA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LA_1LA0RC_1RD1RC_1LE0RC_HHH0LF_1LE0LA.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^8.4 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting (clean race); trigger: POW; shield: partial; hazard: 318 bottom reaches in $10^7$ steps ($29\to73\to204$ per decade), $x$ spread over $10^3$–$10^4$; residual hazard $\approx0.2$; near-misses $251, 513, 514, 61, 132$.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsValidAcceleration` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA`.
>
> Each digit stack $S = [s_0, s_1, \dots]$ encodes unary blocks $1^{s_i + 1}$ separated by single
> zeros (`encStack`), ordered from the tape head outward. Starting from `init []`, the machine
> reaches $D(1, 0, [], [])$ in 7 raw steps, where:
> - $D(a, b, L, R)$ has state `D` reading `0` between `encStack (a :: b :: L)` and `encStack R`.
> - $E(a, L, R)$ has state `<E` reading `10` on the left of `encStack (a :: L)` and `encStack R`.
>
> ## Accelerated Transition Rules
>
> ```text
> sweepD(a, b, L, [])     = D(a, b, L, [])
> sweepD(a, b, L, d :: R) = sweepD(d, a, b :: L, R)
>
> D(2k, b, L, [])         -> E(b + k, L, [k])
> D(2k, b, L, d :: R)     -> E(b + k, L, (d + k + 1) :: R)
> D(2k + 1, b, L, [])     -> D(k, b + k + 2, bumpHead L, [])
> D(2k + 1, b, L, d :: R) -> sweepD(d + k + 1, b + k + 2, bumpHead L, R)
> E(0, [], R)             -> Halt
> E(0, b :: L, R)         -> E(b, L, 0 :: R)
> E(1, [], R)             -> sweepD(0, 1, [0], R)
> E(1, b :: L, R)         -> sweepD(0, b + 2, bumpHead L, R)
> E(a + 2, [], R)         -> D(a, 0, [], 0 :: R)
> E(a + 2, b :: L, R)     -> D(a, b + 1, L, 0 :: R)
>
> Start: D(1, 0, [], []), reached after 7 raw TM steps
> ```
>
> Restricting to the $R = []$ return section and contracting intermediate $E$ and $D(\dots, 0 :: R)$
> chains (`runE`) eliminates both state $E$ and the right stack $R$, yielding a single-stack system
> $D_{\mathrm{HL}}(a, b, L) := D(a, b, L, [])$ starting at $D_{\mathrm{HL}}(1, 0, [])$.
>
> ## Hardness
>
> *Hardness class:* Problem S2 — trigger **POW (bottom funnel $x+2 = 2^k$)**, growth power-law regime,
> shield partial (mode $D$ never halts).
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting (clean race).
>
> *Hazard:* 318 bottom reaches in $10^7$ steps ($29\to73\to204$ per decade), $x$ spread over
> $10^3$–$10^4$; residual hazard $\approx0.2$; near-misses $251, 513, 514, 61, 132$
>
> *Simulated horizon:* $10^7$ macro-steps (exact); pumping test: 72 perturbed configurations, 0 halts
> in $10^5$ steps
>
> *Why it is hard:* rung-by-rung halving with carry on $\mathrm{List}(\mathbb N)$
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (encode start)
sweep_A
    (k : ℕ) (l r : tape) : (((l <+ ([1] ^ k))) <{{A}} r) [target]⊢* (l <{{A}} (([1] ^ k) +> r))
sweep_C
    (k : ℕ) (l r : tape) : (l {{C}}> (([1] ^ k) +> r)) [target]⊢* ((l <+ ([1] ^ k)) {{C}}> r)
step_D_to_E
    (L R : List ℕ) : (cfgD L R) [target]⊢⁺ (cfgE L (bumpHead R))
step_EL10_to_E
    (L R : List ℕ) : (cfgEL10 L R) [target]⊢⁺ (cfgE L (0 :: R))
rule_E_one_nil
    (R : List ℕ) : (cfgE [1] R) [target]⊢⁺ (cfgDR [10] R)
rule_E_ge2
    (a : ℕ) (L R : List ℕ) : (cfgE ((a + 2) :: L) R) [target]⊢⁺ (cfgD (a :: bumpHead L) R)
reaches_sweepD
    (a b : ℕ) (L R : List ℕ) : (cfgDR (a :: b :: L) R) [target]⊢* (encode (sweepD a b L R))
rule_D_ge2
    (a : ℕ) (L R : List ℕ) : (cfgD ((a + 2) :: L) R) [target]⊢⁺ (cfgD (a :: bumpHead L) (bumpHead R))
rule_D_ge2_iter
    (k a b : ℕ) (L R : List ℕ) : (cfgD ((2 * k + a) :: b :: L) R) [target]⊢* (cfgD (a :: (b + k) :: L) (bumpHead^[k] R))
step_D_even
    (k b : ℕ) (L R : List ℕ) : (cfgD ((2 * k) :: b :: L) R) [target]⊢⁺ (cfgEL10 ((b + k) :: L) (bumpHead (bumpHead^[k] R)))
step_D_odd
    (k b : ℕ) (L R : List ℕ) : (cfgD ((2 * k + 1) :: b :: L) R) [target]⊢⁺ (cfgDR ((b + k + 2) :: bumpHead L) (bumpHead (bumpHead^[k] R)))
halt_E_zero_nil
    (R : List ℕ) : ∃ cfg', ReachesStar target (encode (.E 0 [] R)) cfg' ∧ (step target cfg').isNone
rule_E_one_cons
    (a : ℕ) (L R : List ℕ) : (cfgE (1 :: a :: L) R) [target]⊢⁺ (cfgDR ((a + 2) :: bumpHead L) R)
rule_DR_cons
    (d : ℕ) (L R : List ℕ) : (cfgDR L (d :: R)) [target]⊢⁺ (cfgDR (d :: L) R)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 1 0 E> 1` | 4 | 1 of 4 cells wrong, 222,505 times | `halt_E_zero_nil` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "F10's halving map reaches a critical frame": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_DoublingShort.v, line 9](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_DoublingShort.v#L9): `scan_one:  scan b (digit b 1 L) R -[b]=> scan b L (trail b *> R)`

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Newer tracker: Our experiments suggest the outcome turns on chaotic digits.
- Tracker: simulated to: 7.7e18 steps

## Used here

- DeepMind's map ran here for 81,919 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^23.6 steps (trusted).
