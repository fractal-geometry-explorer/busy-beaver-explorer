# What others know about 1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LA_1LC0RE_HHH0LD_1RE0LF_1RA1RE_1LA0LB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LA_1LC0RE_HHH0LD_1RE0LF_1RA1RE_1LA0LB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^7.1 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsValidAcceleration` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB`.
>
> Left-stack digits $L = [a_0, a_1, \dots]$ encode unary blocks $1^{a_i + 1}$ separated by single
> zeros (`encStack`), and right-stack digits $R = [d_0, d_1, \dots]$ encode unary blocks
> $1^{d_i + 1}$ separated by `000` (`encRight`), both ordered from the tape head outward. Every
> reachable `B` stack is non-empty and has no interior zeros (`toLeft pre bot` maps `(pre, bot)` to
> `(p_0 + 1) :: \dots :: [bot]`). Starting from `init []`, the machine reaches $B([], 0, [])$ in 1
> raw step.
>
> ## Accelerated Transition Rules
>
> ```text
> toLeft([], bot)        = [bot]
> toLeft(p :: pre, bot)  = (p + 1) :: toLeft(pre, bot)
>
> drainPos(a, pre, bot, [])      = B((a + 2) :: pre, bot, [])
> drainPos(a, pre, bot, r :: R)  = drainPos(r, a :: pre', bot', R)
>                                  where (pre', bot') = bumpPosBy(1, pre, bot)
>
> peelOnes(1 :: pre, bot, d, R)  = peelOnes(pre, bot, 0, d :: R)
> peelOnes([], 2, d, R)          = Halt
> peelOnes([], 0, d, R)          = drainPos(d, [], 0, R)
> peelOnes([], 1, d, R)          = B([d, 0], 0, R) if d < 2 else drainPos(d - 2, [0], 0, R)
> peelOnes([], b + 3, d + 1, R)  = drainPos(d, [b], 0, R)
> peelOnes([], b + 3, 0, R)      = stride-2 countdown by m = b / 2, then exit / drainPos
> peelOnes(0 :: pre, bot, d, R)  = C(1) exit on cOneTail(pre, bot) (via drainPos if d >= 2)
> peelOnes((b+2) :: pre, bot, ..)= drainPos if d >= 1, else stride-2 countdown by m = b / 2
>
> B(pre, bot, [])      -> peelOnes(pre, bot, 0, [])
> B(pre, bot, r :: R)  -> peelOnes(pre, bot, r + 1, R)
>
> Start: B([], 0, []), reached after 1 raw TM step
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    (init []) [target]⊢* (encode start)
walk_A_left
    (k : ℕ) (l r : tape) : ((l <+ ([1] ^ k)) <{{A}} r) [target]⊢* (l <{{A}} (([1] ^ k) +> r))
walk_E_right
    (k : ℕ) (l r : tape) : (l {{E}}> (([1] ^ k) +> r)) [target]⊢* ((l <+ ([1] ^ k)) {{E}}> r)
rule_B_to_C
    (L R : List ℕ) : (cfgB L R) [target]⊢⁺ (cfgC L (headDigit R) R.tail)
halt_C_nil
    (d : ℕ) (R : List ℕ) : ∃ cfg', ReachesStar target (cfgC [] d R) cfg' ∧ (step target cfg').isNone
finish_E_to_B
    (d : ℕ) (L R : List ℕ) : ((((encStack L).cons 0) <+ ([1] ^ d)) {{E}}> (append [000] (encRight R))) [target]⊢⁺ (cfgB ((d + 1) :: L) R)
rule_C_zero_nil
    (d : ℕ) (R : List ℕ) : (cfgC [0] d R) [target]⊢⁺ (cfgB [d + 3, 0] R)
rule_C_one
    (L : List ℕ) (d : ℕ) (R : List ℕ) : (cfgC (1 :: L) d R) [target]⊢⁺ (cfgB ((d + 1) :: (headDigit L + 1) :: bumpHead L.tail) R)
rule_C_two
    (L : List ℕ) (d : ℕ) (R : List ℕ) : (cfgC (2 :: L) d R) [target]⊢⁺ (cfgC L 0 (d :: R))
rule_C_three
    (L : List ℕ) (d : ℕ) (R : List ℕ) : (cfgC (3 :: L) d R) [target]⊢⁺ (cfgB ((d + 2) :: 1 :: bumpHead L) R)
rule_C_ge4
    (a : ℕ) (L : List ℕ) (d : ℕ) (R : List ℕ) : (cfgC ((a + 4) :: L) d R) [target]⊢⁺ (cfgB (1 :: a :: L) (d :: R))
rule_C_ge4_contract
    (a : ℕ) (L : List ℕ) (d : ℕ) (R : List ℕ) : (cfgC ((a + 4) :: L) d R) [target]⊢⁺ (cfgB ((d + 2) :: (a + 2) :: bumpHead L) R)
rule_C_ge3_pos
    (b : ℕ) (L : List ℕ) (d : ℕ) (R : List ℕ) : (cfgC ((b + 3) :: L) (d + 1) R) [target]⊢⁺ (cfgB ((d + 3) :: (b + 1) :: bumpHead L) R)
countdown_step
    (a : ℕ) (L R : List ℕ) : (cfgC ((a + 4) :: L) 0 R) [target]⊢⁺ (cfgC ((a + 2) :: bumpHead L) 0 (bumpHead R))
countdown_loop
    (m a : ℕ) (L R : List ℕ) : (cfgC ((a + 2 * m + 2) :: L) 0 R) [target]⊢* (cfgC ((a + 2) :: bumpHeadBy m L) 0 (bumpHeadBy m R))
rule_C_three_zero_contract
    (L R : List ℕ) : (cfgC (3 :: L) 0 R) [target]⊢⁺ (cfgC (1 :: bumpHead L) 0 (bumpHead R))
b_ge3_step
    (a : ℕ) (L : List ℕ) (r : ℕ) (R : List ℕ) : (cfgB ((a + 3) :: L) (r :: R)) [target]⊢⁺ (cfgB ((r + 3) :: (a + 1) :: bumpHead L) R)
reaches_drainPos
    (a : ℕ) (pre : List ℕ) (bot : ℕ) (R : List ℕ) : (cfgB ((a + 3) :: toLeft pre bot) R) [target]⊢* (encode (drainPos a pre bot R))
c_three_odd_singleton
    (m r₂ : ℕ) (R₂' : List ℕ) : (cfgC (3 :: bumpHeadBy m []) 0 (r₂ :: R₂')) [target]⊢⁺ (encode (drainPos r₂ [m + 3] 1 R₂'))
reaches_peelOnes
    (pre : List ℕ) (bot d : ℕ) (R : List ℕ) : match peelOnes pre bot d R with | some s' => ReachesPlus target (cfgC (toLeft pre bot) d R) (encode s') | none => ∃ cfg', ReachesStar target (cfgC (toLeft pre bot) d R) cfg' ∧ (step target cfg').isNone
step_accel
    (s : State) : match next s with | some s' => ReachesPlus target (encode s) (encode s') | none => ∃ cfg', ReachesStar target (encode s) cfg' ∧ (step target cfg').isNone
c_three_odd_cons
    (pre₂ : List ℕ) (bot₂ r₂ : ℕ) (R₂' : List ℕ) : (cfgC (3 :: toLeft pre₂ bot₂) 0 (r₂ :: R₂')) [target]⊢⁺ (encode (List.casesOn pre₂ (drainPos r₂ [bot₂ + 4] 1 R₂') fun q qs => let (pre₃, bot₃) := bumpPosBy 2 qs bot₂ drainPos r₂ ((q + 5) :: pre₃) bot₃ R₂'))
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `C> 0` | 0 | never in this state on this cell | `halt_C_nil` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "Unary blocks used up together": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv.v, line 1468](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv.v#L1468): proved to halt together with `1LB1RA_1RC0LF_---0RD_1LE0RE_1RA0RB_1LA1LF`

## Wiki and community tracker

- Tracker class: Cubic Mess.
- Tracker: simulated to: 7.6e18 steps

## Used here

- DeepMind's map ran here for 163,839 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^39.0 steps (trusted).
