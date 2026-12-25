# What others know about 1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LD_1LC1RD_0LE1LA_0RB1RD_HHH0LF_1RA1LF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LD_1LC1RD_0LE1LA_0RB1RD_HHH0LF_1RA1LF.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Halving Tower (2-Adic Stack). Their stated simulation reach: 10^20.1 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting; trigger: POW; shield: partial; hazard: 21 exposures in $3\times10^6$ steps ($1292\to646\to323$, $94000\to\dots\to5875$), odd parts $\ge323$; negligible residual hazard, no invariant known.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsValidAcceleration` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`.
>
> Each digit stack $S = [s_0, s_1, \dots]$ encodes unary blocks $1^{s_i + 1}$ separated by single
> zeros (`encStack`), ordered from the tape head outward. Starting from `init []`, the machine
> reaches $C(0, [0], [1])$ in 19 raw steps, where $C(a, L, R)$ has state `C` reading `0` between
> `encStack (a :: L)` and `encStack R`.
>
> ## Accelerated Transition Rules
>
> ```text
> transferD(a, L, [])     = C(a, L, [0])
> transferD(a, L, d :: R) = transferD(d, a :: L, R)
>
> C(0, [], R)      -> Halt
> C(0, b :: L, R)  -> transferD(b, L, bumpHead (bumpHead R))
> C(1, [], R)      -> C(0, [], 0 :: R)
> C(1, b :: L, R)  -> C(b + 1, L, 0 :: R)
> C(a + 2, L, R)   -> C(a, bumpHead L, bumpHead R)
>
> Start: C(0, [0], [1]), reached after 19 raw TM steps
> ```
>
> Restricting to the Poincaré return section $R = [0]$ eliminates the right stack completely, yielding
> a single-stack transition system $C_{\mathrm{HL}}(a, L) := C(a, L, [0])$ starting at
> $C_{\mathrm{HL}}(3, [0])$.
>
> ## Hardness
>
> *Hardness class:* Problem S4 — trigger **POW (power-of-two bottom exposure)**, growth
> mass-conserving ($\Delta M = 0$), log-depth tower, shield partial
> (the empty-left configuration $C([],R)$ is unreachable).
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting.
>
> *Hazard:* 21 exposures in $3\times10^6$ steps ($1292\to646\to323$, $94000\to\dots\to5875$), odd
> parts $\ge323$; negligible residual hazard, no invariant known
>
> *Simulated horizon:* $3\times10^6$ macro-steps (exact); pumping test: 13 perturbed configurations, 0
> halts
>
> *Why it is hard:* Single-Pass Drainage Law $b_{i+1} = a_{i+1}+q_i+1$, $q_{k-1} = 2^m-1$, $u = 2^m$
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (encode start)
walk_D
    (k : ℕ) (l r : tape) : (l {{D}}> (([1] ^ k) +> r)) [target]⊢* ((l <+ ([1] ^ k)) {{D}}> r)
walk_F
    (k : ℕ) (l r : tape) : ((l <+ ([1] ^ k)) <{{F}} r) [target]⊢* (l <{{F}} (([1] ^ k) +> r))
rule_D_nil
    (a : ℕ) (L : List ℕ) : (cfgD (a :: L) []) [target]⊢⁺ (encode (.C a L [0]))
reaches_transferD
    (a : ℕ) (L R : List ℕ) : (cfgD (a :: L) R) [target]⊢⁺ (encode (transferD a L R))
halt_C_zero_nil
    (R : List ℕ) : ∃ cfg', ReachesStar target (encode (.C 0 [] R)) cfg' ∧ (step target cfg').isNone
rule_C_one
    (L R : List ℕ) : (cfgC (1 :: L) R) [target]⊢⁺ (cfgC (bumpHead L) (0 :: R))
rule_C_ge2
    (a : ℕ) (L R : List ℕ) : (encode (.C (a + 2) L R)) [target]⊢⁺ (encode (.C a (bumpHead L) (bumpHead R)))
rule_D_cons
    (d : ℕ) (L R : List ℕ) : (cfgD L (d :: R)) [target]⊢⁺ (cfgD (d :: L) R)
rule_C_zero_cons
    (b : ℕ) (L R : List ℕ) : (encode (.C 0 (b :: L) R)) [target]⊢⁺ (cfgD (b :: L) (bumpHead (bumpHead R)))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 0 1 C> 0` | 10 | 1 of 4 cells wrong, 2 times; always the cell 3 to the left | `halt_C_zero_nil` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "A power of two reaches the left end": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_CarryWaveShort.v, line 11](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_CarryWaveShort.v#L11): `to_zig:  wave i (2+n) (put L y) R -[i]=> zig i (1+y) n 1 L R`
- [verify/Eqv_Misc.v, line 509](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc.v#L509): proved to halt together with `1RB0LB_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`

## Other repositories

- [Yeyito777/bbchallenge-discoveries: bb6-reductions/g16](https://github.com/Yeyito777/bbchallenge-discoveries/tree/36e60d3/bb6-reductions/g16) (9 files name this machine)

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Newer tracker: Twin tables in the Cubic Mess class.
- Tracker: simulated to: 1.0e17 steps

## Used here

- DeepMind's map ran here for 23,068,671 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^26.0 steps (trusted).
