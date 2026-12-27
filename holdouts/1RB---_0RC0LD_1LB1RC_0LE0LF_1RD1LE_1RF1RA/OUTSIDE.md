# What others know about 1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RBHHH_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RBHHH_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Halving Tower (2-Adic Stack). Their stated simulation reach: 10^8.8 steps (7 December snapshot, method not stated).
- Their hardness note: verdict: probviously non-halting; trigger: POW; shield: partial; hazard: E1 Group 39 with `1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF` (same table, different seed); not separately measured.
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsValidAcceleration` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA`.
>
> Each digit stack $S = [s_0, s_1, \dots]$ encodes unary blocks $1^{s_i + 1}$ separated by single
> zeros (`encStack`), ordered from the tape head outward. Starting from `init []`, the machine
> reaches $CR(0, 0, [], 0, [])$ in 5 raw steps, where $CR(a, b, L, d, R)$ has state `C` reading `0`
> with `encStack (a :: b :: L)` on the left and `1^d 0 (encStack R)` to its right.
>
> ## Accelerated Transition Rules
>
> ```text
> stepZero(0, d, L, R)      = CR(d + 1, c, L', r, R')   where (c, L') = bump2(L), (r, R') = bump1(R)
> stepZero(1, d, L, R)      = CR(0, c, L', d + 1, R)    where (c, L') = bump2(L)
> stepZero(b + 2, d, L, R)  = CR(b, c, L', 0, d :: R)   where (c, L') = bump2(L)
>
> stepOne(b, L, [])             = CR(0, b + 5, L, 0, [])
> stepOne(b, L, [0])            = CR(0, b + 5, L, 0, [])
> stepOne(b, L, 0 :: r2 :: R3)  = CR(r2 + 1, b + 5, L, r, R')  where (r, R') = bump1(R3)
> stepOne(b, L, (e + 1) :: R2)  = CR(e, b + 5, L, r, R')       where (r, R') = bump1(R2)
>
> For d = 0, let q = a / 3, b1 = b + 2*q, R1 = bumpHeadBy(q, R):
> CR(a, b, L, 0, R) [a % 3 = 0] -> stepZero(b1, 0, L, R1)
> CR(a, b, L, 0, R) [a % 3 = 1] -> stepOne(b1, L, R1)
> CR(a, b, L, 0, R) [a % 3 = 2] -> CR(0, b1 + 2, L, r + 1, R')   where (r, R') = bump1(R1)
>
> CR(0, b, L, d + 1, R)         -> stepZero(b, d + 1, L, R)
> CR(1, b, L, d + 1, R)         -> Halt
> CR(a + 2, b, L, d + 1, R)     -> CR(d + 1, a + 1, b :: L, r, R')  where (r, R') = bump1(R)
>
> Start: CR(0, 0, [], 0, []), reached after 5 raw TM steps
> ```
>
> ## Hardness
>
> *Hardness class:* S5 sibling — trigger **POW**, growth —, shield partial.
>
> *Verdict (heuristic, from exact accelerated simulation of the certified rules):* probviously
> non-halting.
>
> *Hazard:* E1 Group 39 with #549 (same table, different seed); not separately measured
>
> *Simulated horizon:* family-level
>
> *Why it is hard:* see `1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF`
>
> See `BusyBeaver.BB6.Hardness` for the vocabulary and the full table.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    (init []) [target]⊢* (encode start)
walk_C_right
    (k : ℕ) (l r : tape) : (l {{C}}> (([1] ^ k) +> r)) [target]⊢* ((l <+ ([1] ^ k)) {{C}}> r)
walk_E_left
    (k : ℕ) (l r : tape) : ((l <+ ([1] ^ k)) <{{E}} r) [target]⊢* (l <{{E}} (([1] ^ k) +> r))
rule_CR_zero_zero
    (d : ℕ) (L R : List ℕ) : (cfgCR (0 :: 0 :: L) d R) [target]⊢⁺ (cfgB (bumpHead (bumpHead L)) ((d + 1) :: R))
rule_CR_zero_one
    (d : ℕ) (L R : List ℕ) : (cfgCR (0 :: 1 :: L) d R) [target]⊢⁺ (cfgB (bumpHead (bumpHead L)) (0 :: d :: R))
rule_CR_zero_ge2
    (b d : ℕ) (L R : List ℕ) : (cfgCR (0 :: (b + 2) :: L) d R) [target]⊢⁺ (encode (.CR b (bump2 L).1 (bump2 L).2 0 (d :: R)))
reaches_stepZero
    (b d : ℕ) (L R : List ℕ) : (encode (.CR 0 b L d R)) [target]⊢⁺ (encode (stepZero b d L R))
rule_CR_ge2
    (a b d : ℕ) (L R : List ℕ) : (encode (.CR (a + 2) b L d R)) [target]⊢⁺ (cfgB ((a + 1) :: b :: L) (d :: R))
halt_CR_one_succ
    (b d : ℕ) (L R : List ℕ) : ∃ cfg', ReachesStar target (encode (.CR 1 b L (d + 1) R)) cfg' ∧ (step target cfg').isNone
rule_CR_one_zero
    (b : ℕ) (L R₁ : List ℕ) : (encode (.CR 1 b L 0 R₁)) [target]⊢⁺ (encode (stepOne b L R₁))
peel_three_step
    (a b : ℕ) (L R : List ℕ) : (encode (.CR (a + 3) b L 0 R)) [target]⊢⁺ (encode (.CR a (b + 2) L 0 (bumpHead R)))
peel_three_loop
    (q r b : ℕ) (L R : List ℕ) : (encode (.CR (r + 3 * q) b L 0 R)) [target]⊢* (encode (.CR r (b + 2 * q) L 0 (bumpHeadBy q R)))
rule_CR_two_zero
    (b : ℕ) (L R₁ : List ℕ) : (encode (.CR 2 b L 0 R₁)) [target]⊢⁺ (encode (.CR 0 (b + 2) L ((bump1 R₁).1 + 1) (bump1 R₁).2))
step_accel
    (s : State) : match next s with | some s' => ReachesPlus target (encode s) (encode s') | none => ∃ cfg', ReachesStar target (encode s) cfg' ∧ (step target cfg').isNone
rule_B_cons_nil
    (a : ℕ) (L : List ℕ) : (cfgB (a :: L) []) [target]⊢⁺ (cfgB (a :: L) [0])
rule_B_cons
    (a d : ℕ) (L R : List ℕ) : (cfgB (a :: L) (d :: R)) [target]⊢⁺ (encode (.CR d a L (bump1 R).1 (bump1 R).2))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 1 1 C> 0 1` | 7 | 1 of 4 cells wrong, 1,509 times | `halt_CR_one_succ` |

- Not shown to be complete: there may be other ways to halt.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v2.v, line 460](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L460): proved to halt together with `1LB1RA_0RA0LC_0LD0LE_1RC1LD_1RE1RF_1RB---`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m35](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m35) (3 files name this machine)

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Newer tracker: Halts if and only if it reaches one of three critical pairs.
- Tracker: simulated to: 2.7e19 steps

## Used here

- DeepMind's map ran here for 262,143 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^23.4 steps (trusted).
