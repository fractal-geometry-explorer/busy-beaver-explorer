# What others know about 1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_HHH0RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_HHH0RB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: 2nd-Order Stride-k Digit-Stack. Their stated simulation reach: 10^2,596 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsValidAcceleration` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB`.
>
> Left-stack digits $L = [a_0, a_1, \dots]$ encode unary blocks $1^{a_i + 1}$ separated by `00`
> (`encStack2`), and right-stack digits $R = [d_0, d_1, \dots]$ encode unary blocks $1^{d_i + 1}$
> separated by single zeros (`encStack`), both ordered from the tape head outward. Starting from
> `init []`, the machine reaches $C(1, [], [0, 0])$ in 12 raw steps, where $C(a, L, R)$ has state
> `C` reading `0` between `encStack2 (a :: L)` and `encStack R`.
>
> ## Accelerated Transition Rules
>
> ```text
> bump2([])      = (1, [])
> bump2(b :: L)  = (b + 2, L)
>
> d0Out([])           = [0]
> d0Out([d])          = [d + 1]
> d0Out(d :: r :: R)  = (r + d + 2) :: R
>
> scanOnes(a, L, [])           = Halt
> scanOnes(a, L, [0])          = C(b, L', [a + 2, 0])               where (b, L') = bump2(L)
> scanOnes(a, L, 0 :: r :: R)  = C(b, L', (a + r + 3) :: d0Out(R))  where (b, L') = bump2(L)
> scanOnes(a, L, 1 :: R)       = scanOnes(0, a :: L, R)
> scanOnes(a, L, (r + 2) :: R) = C(a + 2, L, r :: d0Out(R))
>
> C(a, L, R) -> scanOnes(a, L, R)
>
> Start: C(1, [], [0, 0]), reached after 12 raw TM steps
> ```
>
> Contracting full parity peels $r_0 = 2k + (r_0 \bmod 2)$ via `d0Iter` and leading `1`-peels via
> `scanEpoch` yields a single-epoch high-level transition system $C_{\mathrm{HL}}(a, L, R)$ starting
> at $C_{\mathrm{HL}}(1, [], [0, 0])$.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    (init []) [target]⊢* (encode start)
walk_E_right
    (d : ℕ) (l r : tape) : (l {{E}}> (([1] ^ d) +> r)) [target]⊢* ((l <+ ([1] ^ d)) {{E}}> r)
shift_A1_left
    (d : ℕ) (l r : tape) : (Cfg.headRight A (l <+ ([1] ^ d)) (ListBlank.cons 1 r)) [target]⊢* (Cfg.headRight A l (ListBlank.cons 1 (([1] ^ d) +> r)))
d0_to_e0
    (L R : List ℕ) : (cfgD0 L R) [target]⊢⁺ (cfgE0 L (d0Out R))
rule_A0_zero
    (L R : List ℕ) : (cfgA0 L (0 :: R)) [target]⊢⁺ (encode (.C (bump2 L).1 (bump2 L).2 R))
rule_A1_succ
    (a : ℕ) (L R : List ℕ) : (cfgA1 ((a + 1) :: L) R) [target]⊢⁺ (cfgA1 (a :: L) (bumpHead R))
a1_peel
    (k : ℕ) (L : List ℕ) (d : ℕ) (R : List ℕ) : (cfgA1 (k :: L) (d :: R)) [target]⊢* (cfgA1 (0 :: L) ((d + k) :: R))
a1_zero_exit
    (L : List ℕ) (d : ℕ) (R : List ℕ) : (cfgA1 (0 :: L) (d :: R)) [target]⊢⁺ (encode (.C (bump2 L).1 (bump2 L).2 ((d + 1) :: R)))
e0_to_c0
    (a : ℕ) (L R : List ℕ) : (cfgE0 (a :: L) R) [target]⊢⁺ (encode (.C (bump2 L).1 (bump2 L).2 (a :: R)))
d0_to_c0
    (a : ℕ) (L R : List ℕ) : (cfgD0 (a :: L) R) [target]⊢⁺ (encode (.C (bump2 L).1 (bump2 L).2 (a :: d0Out R)))
b0_peel
    (d a : ℕ) (L R : List ℕ) : (cfgB0 (a :: L) (d :: R)) [target]⊢⁺ (cfgD0 ((a + d + 1) :: L) R)
halt_C_nil
    (a : ℕ) (L : List ℕ) : ∃ cfg', ReachesStar target (encode (.C a L [])) cfg' ∧ (step target cfg').isNone
rule_C_zero_nil
    (a : ℕ) (L : List ℕ) : (encode (.C a L [0])) [target]⊢⁺ (encode (.C (bump2 L).1 (bump2 L).2 [a + 2, 0]))
rule_C_one
    (a : ℕ) (L R : List ℕ) : (encode (.C a L (1 :: R))) [target]⊢⁺ (encode (.C 0 (a :: L) R))
rule_C_ge2
    (a r : ℕ) (L R : List ℕ) : (encode (.C a L ((r + 2) :: R))) [target]⊢⁺ (encode (.C (a + 2) L (r :: d0Out R)))
reaches_scanOnes
    (a : ℕ) (L R : List ℕ) : match scanOnes a L R with | some s' => ReachesPlus target (encode (.C a L R)) (encode s') | none => ∃ cfg', ReachesStar target (encode (.C a L R)) cfg' ∧ (step target cfg').isNone
step_accel
    (s : State) : match next s with | some s' => ReachesPlus target (encode s) (encode s') | none => ∃ cfg', ReachesStar target (encode s) cfg' ∧ (step target cfg').isNone
rule_B0_cons_zero
    (a : ℕ) (L R : List ℕ) : (cfgB0 (a :: L) (0 :: R)) [target]⊢⁺ (cfgD0 ((a + 1) :: L) R)
rule_B0_cons_succ
    (a d : ℕ) (L R : List ℕ) : (cfgB0 (a :: L) ((d + 1) :: R)) [target]⊢⁺ (cfgB0 ((a + 1) :: L) (d :: R))
rule_C_zero_cons
    (a r : ℕ) (L R : List ℕ) : (encode (.C a L (0 :: r :: R))) [target]⊢⁺ (encode (.C (bump2 L).1 (bump2 L).2 ((a + r + 3) :: d0Out R)))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `C> 0 0` | 1 | 1 of 1 cells wrong, 13,120 times | `halt_C_nil` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "The recursion G meets G(4) before G(6)": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m30](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m30)

## Wiki and community tracker

- Tracker class: Quadratic Mess.
- Newer tracker: A nested recursion G(b) = b + G(1 + G(b/2 - 2)). It halts if and only if it evaluates G(4).
- Tracker: simulated to: 4.5e79 steps

## Used here

- DeepMind's map ran here for 142,606,335 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^9,700 steps (native).
