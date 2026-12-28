# What others know about 1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_HHH0RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_HHH0RC.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Space Needle. Their stated simulation reach: 10^5,870 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout
> `1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC`
> (see <https://wiki.bbchallenge.org/wiki/User:RobinCodes/Next_Steps>)
> (`1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC` (suspect_112, listed on User:RobinCodes/Next_Steps)).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$C(k, a, b) := 0^\infty\,(10101)^k\,\mathrm{C}{>}\,0\,1\,0\,1^a\,0\,1^b\,0^\infty$$
> at $C(0, 2, 0)$ in 10 steps, and every $C(k, a, b)$ advances in `ReachesPlus` either to another
> $C(k', a', b')$ or to a halting configuration.
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> C(k, a, b) = 0^inf (10101)^k C> 0 1 0 1^a 0 1^b 0^inf
>
> Helper drainB(b, w):
>   drainB(0, w)        = (w + 1, 0)
>   drainB(2m + 2, w)   = (5m + w + 6, 0)
>   drainB(1, w)        = (w + 1, 0)
>   drainB(3, w)        = (w + 1, 1)
>   drainB(5, w)        = Halt
>   drainB(6q + 7, w)   = (6q + w + 7, 0)
>   drainB(6q + 9, w)   = (5q + w + 6, q + 2)
>   drainB(6q + 11, w)  = drainB(q, 5q + w + 12)
>
> Accelerated transitions:
>   C(k, 0, b)          -> Halt
>   C(k, 1, 0)          -> Halt
>   C(k, 1, 1)          -> Halt
>   C(k, 1, b + 2)      -> C(0, a', b')     if drainB(b, 5k + 7) = (a', b'), else Halt
>   C(k, 2, 0)          -> C(0, 5k + 6, 0)
>   C(k, 2, 2)          -> C(0, 5k + 6, 1)
>   C(k, 2, 2m + 4)     -> C(k + 1, 2m + 1, 1)
>   C(k, 2, 2m + 1)     -> C(k + 1, 2m + 2, 0)
>   C(k, 2n + 4, b)     -> C(k + 1, a', b') if drainB(b, 2n + 1) = (a', b'), else Halt
>   C(k, 3, b)          -> C(0, 5k + b + 6, 0)
>   C(k, 5, b)          -> C(0, 5k + 6, b + 1)
>   C(k, 2n + 7, b)     -> C(k + 1, 2n + 1, b + 1)
>
> Start: C(0, 2, 0), reached after 10 raw TM steps
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_C 0 2 0)
shift_A_11_eblock
    (m : ℕ) (L : tape) (xs : List EBlock) (r : tape) : ReachesStar target (Cfg.headRight A (e_tape L xs) (append ([1] ^ (2 * m)) r)) (Cfg.headRight A (e_tape L (add_b01 m xs)) r)
sweep_E_tape
    (xs : List EBlock) (L : tape) (a : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight E (e_tape L xs) (append [01] (append ([1] ^ a) r))) (Cfg.headRight C L (append [010] (append ([1] ^ (a + eblockWeight xs)) r)))
bounce_B_even
    (m : ℕ) (L : tape) : ReachesPlus target (Cfg.headRight B L (append ([1] ^ (2 * m + 2)) default)) (Cfg.headRight C L (append [010] (append ([1] ^ (2 * m + 2)) (append [0] (append ([1] ^ 0) default)))))
bounce_B_odd
    (m : ℕ) (L : tape) : ReachesPlus target (Cfg.headRight B L (append ([1] ^ (2 * m + 5)) default)) (Cfg.headRight C L (append [010] (append ([1] ^ (2 * m + 1)) (append [0] (append ([1] ^ 1) default)))))
step_C_odd_ge7
    (m : ℕ) (L : tape) (b : ℕ) : ReachesPlus target (Cfg.headRight C L (append [010] (append ([1] ^ (2 * m + 7)) (append [0] (append ([1] ^ b) default))))) (Cfg.headRight C (append [10101] L) (append [010] (append ([1] ^ (2 * m + 1)) (append [0] (append ([1] ^ (b + 1)) default)))))
step_C_even_b0
    (m : ℕ) (L : tape) : ReachesPlus target (Cfg.headRight C L (append [010] (append ([1] ^ (2 * m + 4)) (append [0] (append ([1] ^ 0) default))))) (Cfg.headRight C (append [10101] L) (append [010] (append ([1] ^ (2 * m + 2)) (append [0] (append ([1] ^ 0) default)))))
loop_C_even_b0
    (m : ℕ) (L : tape) (xs : List EBlock) : ReachesStar target (Cfg.headRight C (e_tape L xs) (append [010] (append ([1] ^ (2 * m + 2)) (append [0] (append ([1] ^ 0) default))))) (Cfg.headRight C (e_tape L (add_b10101 m xs)) (append [010] (append ([1] ^ 2) (append [0] (append ([1] ^ 0) default)))))
loop_C_odd_ge7
    (q r_rem : ℕ) (L : tape) (xs : List EBlock) (b : ℕ) : ReachesStar target (Cfg.headRight C (e_tape L xs) (append [010] (append ([1] ^ (2 * (r_rem + 3 * q) + 3)) (append [0] (append ([1] ^ b) default))))) (Cfg.headRight C (e_tape L (add_b10101 q xs)) (append [010] (append ([1] ^ (2 * r_rem + 3)) (append [0] (append ([1] ^ (b + q)) default)))))
B_drain
    (b : ℕ) (L : tape) (xs : List EBlock) : match drainB b (eblockWeight xs) with | some (a', b') => ReachesPlus target (Cfg.headRight B (e_tape L (.b1 :: xs)) (append ([1] ^ b) default)) (Cfg.headRight C L (append [010] (append ([1] ^ a') (append [0] (append ([1] ^ b') default))))) | none => ∃ cfg', ReachesPlus target (Cfg.headRight B (e_tape L (.b1 :: xs)) (append ([1] ^ b) default)) cfg' ∧ (step target cfg').isNone
step_C_a0
    (k b : ℕ) : ∃ cfg', ReachesPlus target (cfg_C k 0 b) cfg' ∧ (step target cfg').isNone
step_C_a1_b0
    (k : ℕ) : ∃ cfg', ReachesPlus target (cfg_C k 1 0) cfg' ∧ (step target cfg').isNone
step_C_a1_b1
    (k : ℕ) : ∃ cfg', ReachesPlus target (cfg_C k 1 1) cfg' ∧ (step target cfg').isNone
step_state
    (k a b : ℕ) : match next (.C k a b) with | some s' => ReachesPlus target (encode (.C k a b)) (encode s') | none => ∃ cfg', ReachesPlus target (encode (.C k a b)) cfg' ∧ (step target cfg').isNone
step_C
    (k a b : ℕ) : ∃ cfg', ReachesPlus target (cfg_C k a b) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `C> 0 1 0 0` | 3 | 1 of 3 cells wrong, 9,934 times | `step_C_a0` |
| `C> 0 1 0 1 0 0` | 5 | 1 of 5 cells wrong, 10 times; always the cell 4 to the right | `step_C_a1_b0` |
| `C> 0 1 0 1 0 1 0 0` | 7 | 1 of 7 cells wrong, once; always the cell 2 to the right | `step_C_a1_b1` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "Event maps with a counter run-out": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_Misc.v, line 9](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_Misc.v#L9): `LC_ws:  LC ([D1;D11;D11]^^n) 0 = 0inf <* w^^n`

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m100](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m100) (2 files name this machine)

## Wiki and community tracker

- Tracker class: Bell-like, listed as a cryptid.
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 180,355,071 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^50,000,000 steps (native).
- We have our own proved map: `lean/DMMap.lean` (state (k, a, b), halts when a = 0; a = 1 with b ≤ 1; or a drain of 5 ones (drainB)).
