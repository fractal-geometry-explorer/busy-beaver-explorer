# What others know about 1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RB_1RC0LE_1LD1LA_HHH0LC_1RF1LE_1RA0RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RB_1RC0LE_1LD1LA_HHH0LC_1RF1LE_1RA0RA.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Halving Tower (2-Adic Stack). Their stated simulation reach: 10^8.6 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting (weak race); trigger: EQ; shield: partial; hazard: 232 depth-two visits in $10^7$ steps, $a\in\lbrace 3,4,7,9,11,15 \rbrace$ on 8 of them ($a=1$ halts); $\approx2$ expected halts, 0 observed.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsValidAcceleration` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA`.
>
> Each digit stack $S = [s_0, s_1, \dots]$ encodes unary blocks $1^{s_i + 1}$ separated by single
> zeros (`encStack`), ordered from the tape head outward. Starting from `init []`, the machine
> reaches $F(1, 0, [], 0, [])$ in 16 raw steps, where:
> - $C(a, b, L, r, R)$ has state `C` reading `0` between `(a + 1) :: b :: L` and `1^r 0` + `R`.
> - $F(a, b, L, r, R)$ has state `F` reading `0` between `a :: b :: L` and `1^r 0` + `R`.
>
> ## Accelerated Transition Rules
>
> ```text
> C(0, 0, L, r, R)                  -> Halt
> C(0, 2k + 1, [], r, R)            -> F(2k + 3, 0, [], r, R)
> C(0, 2k + 1, c :: L, r, R)        -> F(2k + 3, c + 1, L, r, R)
> C(0, 2k + 2, [], r, R)            -> C(2k, 0, [], 0, (r + 1) :: R)
> C(0, 2k + 2, c :: L, r, R)        -> C(2k, c + 1, L, 0, (r + 1) :: R)
> C(a + 1, b, L, r, R)              -> F(a, b, L, 0, r :: R)
>
> a' := a + 2 * (r / 2)
> F(a, b, L, 2m, [])                -> C(a' + 2, b, L, 0, [])
> F(a, b, L, 2m, [0])               -> F(0, b + 1, L, a', [])
> F(a, b, L, 2m, 0 :: e :: R)       -> F(a' + 3, b + 1, L, e, R)           (a' even)
> F(a, b, L, 2m, 0 :: e :: R)       -> C(2 * (a' / 2), b + 1, L, 0, (e + 1) :: R) (a' odd)
> F(a, b, L, 2m, (d + 1) :: R)      -> F(0, b + 1, L, a', d :: R)
> F(a, b, L, 2m + 1, [])            -> C(a', b, L, 0, [0])
> F(a, b, L, 2m + 1, e :: R)        -> F(0, a' + 1, b :: L, e, R)
>
> Start: F(1, 0, [], 0, []), reached after 16 raw TM steps
> ```
>
> Contracting every intermediate $C$-chain via structural recursion on $L$ (`exitC`) eliminates
> state $C$ completely, yielding a single-constructor high-level transition system
> $F_{\mathrm{HL}}(a, b, L, r, R)$ starting at $F_{\mathrm{HL}}(1, 0, [], 0, [])$.
>
> ## Hardness
>
> *Hardness class:* Problem S3 — trigger **EQ (depth-two gate)**, growth —, shield partial
> (unreachable states include $\mathrm{CR}\,[]\,R$ and all $0::0::L$ configurations).
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting (weak race).
>
> *Hazard:* 232 depth-two visits in $10^7$ steps, $a\in\lbrace 3,4,7,9,11,15 \rbrace$ on 8 of them
> ($a=1$ halts); $\approx2$ expected halts, 0 observed
>
> *Simulated horizon:* $10^7$ macro-steps (exact)
>
> *Why it is hard:* two-mode halving sweeper; halts iff $L$ drains to $[1,0]$ in $\mathrm{CR}$
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (encode start)
walk_E
    (k : ℕ) (l r : tape) : ((l <+ ([1] ^ k)) <{{E}} r) [target]⊢* (l <{{E}} (([1] ^ k) +> r))
loop_F_peel_two
    (k a : ℕ) (L : List ℕ) (m : ℕ) (r : tape) : (Cfg.headRight F (encStack (a :: L)) (ListBlank.cons 0 (([1] ^ (2 * k + m)) +> r))) [target]⊢* (Cfg.headRight F (encStack ((a + 2 * k) :: L)) (ListBlank.cons 0 (([1] ^ m) +> r)))
f_zero_one_gen
    (a : ℕ) (L : List ℕ) (r_tail : tape) : (Cfg.headRight F (encStack (a :: L)) (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 1 r_tail)))) [target]⊢⁺ (Cfg.headRight F (encStack (0 :: bumpHead L)) (ListBlank.cons 0 (([1] ^ a) +> (ListBlank.cons 0 r_tail))))
a_zero_to_f_peel
    (a : ℕ) (L R_rest : List ℕ) : (Cfg.headRight A (encStack ((a + 1) :: L)) (ListBlank.cons 0 (encStack (0 :: R_rest)))) [target]⊢⁺ (Cfg.headRight F (encStack (0 :: bumpHead L)) (ListBlank.cons 0 (([1] ^ a) +> (ListBlank.cons 0 (ListBlank.cons 0 (encStack R_rest))))))
a_zero_peel_even
    (k e : ℕ) (L R : List ℕ) : (Cfg.headRight A (encStack ((2 * k + 1) :: L)) (ListBlank.cons 0 (encStack (0 :: e :: R)))) [target]⊢⁺ (Cfg.headRight F (encStack ((2 * k + 3) :: bumpHead L)) (ListBlank.cons 0 (encRightTail e R)))
a_zero_peel_odd_shift
    (k e : ℕ) (L R : List ℕ) : (Cfg.headRight A (encStack ((2 * k + 2) :: L)) (ListBlank.cons 0 (encStack (0 :: e :: R)))) [target]⊢⁺ (Cfg.headRight C (encStack ((2 * k + 1) :: bumpHead L)) (ListBlank.cons 0 (encRightTail 0 ((e + 1) :: R))))
halt_C_zero_zero
    (L : List ℕ) (r : ℕ) (R : List ℕ) : ∃ cfg', ReachesStar target (encode (.C 0 0 L r R)) cfg' ∧ (step target cfg').isNone
rule_C_zero_even
    (k : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) : (encode (.C 0 (2 * k + 1) L r R)) [target]⊢⁺ (Cfg.headRight F (encStack ((2 * k + 3) :: bumpHead L)) (ListBlank.cons 0 (encRightTail r R)))
rule_C_zero_odd
    (k : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) : (encode (.C 0 (2 * k + 2) L r R)) [target]⊢⁺ (Cfg.headRight C (encStack ((2 * k + 1) :: bumpHead L)) (ListBlank.cons 0 (encRightTail 0 ((r + 1) :: R))))
rule_C_succ
    (a b : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) : (encode (.C (a + 1) b L r R)) [target]⊢⁺ (encode (.F a b L 0 (r :: R)))
rule_F_zero_nil
    (a b : ℕ) (L : List ℕ) : (encode (.F a b L 0 [])) [target]⊢⁺ (encode (.C (a + 2) b L 0 []))
rule_F_zero_zero_nil
    (a b : ℕ) (L : List ℕ) : (encode (.F a b L 0 [0])) [target]⊢⁺ (encode (.F 0 (b + 1) L a []))
rule_F_zero_succ
    (a b d : ℕ) (L R : List ℕ) : (encode (.F a b L 0 ((d + 1) :: R))) [target]⊢⁺ (encode (.F 0 (b + 1) L a (d :: R)))
rule_F_one_nil
    (a b : ℕ) (L : List ℕ) : (encode (.F a b L 1 [])) [target]⊢⁺ (encode (.C a b L 0 [0]))
rule_F_zero_zero_cons_even
    (k b e : ℕ) (L R : List ℕ) : (encode (.F (2 * k) b L 0 (0 :: e :: R))) [target]⊢⁺ (encode (.F (2 * k + 3) (b + 1) L e R))
rule_F_zero_zero_cons_odd
    (k b e : ℕ) (L R : List ℕ) : (encode (.F (2 * k + 1) b L 0 (0 :: e :: R))) [target]⊢⁺ (encode (.C (2 * k) (b + 1) L 0 ((e + 1) :: R)))
rule_F_one_cons
    (a b e : ℕ) (L R : List ℕ) : (encode (.F a b L 1 (e :: R))) [target]⊢⁺ (encode (.F 0 (a + 1) (b :: L) e R))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 1 0 1 1 C> 0` | 14 | 1 of 5 cells wrong, 75,497 times | `halt_C_zero_zero` |

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "F10's halving map reaches a critical frame": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_DoublingShort.v, line 8](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_DoublingShort.v#L8): `scan_one:  scan b (digit b 1 L) R -[b]=> scan b L (trail b *> R)`

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Tracker note: Analysis. Conjecture: Nonhalt. Simulated to 1e16.34815.
- Newer tracker: Others have worked on it or discussed it.

## Used here

- DeepMind's map ran here for 81,788,927 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^18.6 steps (trusted).
