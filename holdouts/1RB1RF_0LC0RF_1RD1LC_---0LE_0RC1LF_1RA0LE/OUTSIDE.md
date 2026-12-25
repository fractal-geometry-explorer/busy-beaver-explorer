# What others know about 1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_0LC0RF_1RD1LC_HHH0LE_0RC1LF_1RA0LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RF_0LC0RF_1RD1LC_HHH0LE_0RC1LF_1RA0LE.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Space Needle. Their stated simulation reach: 10^10.2 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE`
> (<https://wiki.bbchallenge.org/wiki/1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE>, `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE`,
> `suspect_35`, analyzed by S. Ligocki).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$A(a, b) := 0^\infty\,1^a\,\mathrm{A}{>}\,1^{b+1}\,0^\infty \qquad (a, b \ge 0)$$
> at $A(1, 0)$ in 7 steps, and every $A(a, b)$ advances in `ReachesPlus` either to another
> $A(a', b')$ or to a halting configuration (when $a = 2k + 1$ and $b = 2k + 3$).
>
> ## Collatz-like Acceleration Rules
>
> Writing $A(a, b) = 0^\infty\,1^a\,\mathrm{A}{>}\,1^{b+1}\,0^\infty$ for $a, b \ge 0$ (equivalently
> $0^\infty\,1^a\,\mathrm{A}{>}\,1^B\,0^\infty$ with $B = b + 1 \ge 1$):
>
> ```text
> Consider:
> A(a, b) = 0^inf 1^a A> 1^{b+1} 0^inf
>
> A(2k, 0)            -> A(3, 2k+1)
> A(2k, 1)            -> A(2k+1, 0)
> A(2k, b+2)          -> A(2k+3, b)
> A(2k+1, 2m)         -> A(4m+3, 2k-2m+2)   if m <= k
> A(2k+1, 2m+1)       -> A(4m+7, 2k-2m-2)   if m + 1 <= k
> A(2k+1, 2k+1)       -> A(4k+1, 0)
> A(2k+1, 2k+2)       -> A(4k+7, 0)
> A(2k+1, 2k+3)       -> Halt
> A(2k+1, 2k+4)       -> A(4k+5, 0)
> A(2k+1, 2k+5+c)     -> A(4k+7, c)
>
> Start: A(1, 0), reached after 7 raw TM steps
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_A 1 0)
shift_C_left
    (n : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft C (append ([1] ^ n) l) r) (Cfg.headLeft C l (append ([1] ^ n) r))
shift_E_left
    (n : ℕ) (l r : tape) : ReachesStar target (Cfg.headLeft E (append ([1] ^ (2 * n)) l) r) (Cfg.headLeft E l (append ([01] ^ n) r))
shift_F_right
    (n : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight F l (append ([01] ^ n) r)) (Cfg.headRight F (append ([1] ^ (2 * n)) l) r)
sweep_E_odd_to_A
    (m b : ℕ) : ReachesPlus target (Cfg.headLeft E (append ([1] ^ (2 * m)) (append [1] default)) (append [0] (append [1] (append ([1] ^ b) default)))) (cfg_A (2 * m + 3) b)
sweep_C_to_A
    (m b : ℕ) : ReachesPlus target (Cfg.headLeft C (append ([1] ^ (b + 2)) (append [0] (append ([1] ^ (2 * m)) default))) default) (cfg_A (2 * m + 3) b)
step_A_b0
    (a : ℕ) : ReachesPlus target (cfg_A a 0) (cfg_A 3 (a + 1))
step_R1
    (k : ℕ) : ReachesPlus target (cfg_A (2 * k) 0) (cfg_A 3 (2 * k + 1))
step_R2
    (k : ℕ) : ReachesPlus target (cfg_A (2 * k) 1) (cfg_A (2 * k + 1) 0)
step_R3
    (k b : ℕ) : ReachesPlus target (cfg_A (2 * k) (b + 2)) (cfg_A (2 * k + 3) b)
enter_C
    (k z : ℕ) : ReachesPlus target (cfg_A (2 * k + 1) (z + 1)) (cfg_C 0 k z)
step_C_half
    (x y z : ℕ) : ReachesPlus target (cfg_C x (y + 1) z) (Cfg.headRight A (append ([1] ^ (2 * y + 1)) (append [0] (append ([1] ^ (x + 4)) default))) (append ([1] ^ z) default))
step_C_cycle
    (x y z : ℕ) : ReachesPlus target (cfg_C x (y + 1) (z + 2)) (cfg_C (x + 4) y z)
loop_C
    (t x y z : ℕ) : ReachesStar target (cfg_C x (y + t) (z + 2 * t)) (cfg_C (x + 4 * t) y z)
step_R4
    (k m : ℕ) (hm : m + 1 ≤ k) : ReachesPlus target (cfg_A (2 * k + 1) (2 * m + 1)) (cfg_A (4 * m + 7) (2 * (k - m - 1)))
step_R5
    (k m : ℕ) (hm : m ≤ k) : ReachesPlus target (cfg_A (2 * k + 1) (2 * m)) (cfg_A (4 * m + 3) (2 * (k - m) + 2))
reach_post_loop
    (k d : ℕ) : ReachesPlus target (cfg_A (2 * k + 1) (2 * k + 1 + d)) (Cfg.headRight A (append ([1] ^ (4 * k + 1)) default) (append [100] (append ([1] ^ d) default)))
step_R6
    (k : ℕ) : ReachesPlus target (cfg_A (2 * k + 1) (2 * k + 1)) (cfg_A (4 * k + 1) 0)
step_R7
    (k : ℕ) : ReachesPlus target (cfg_A (2 * k + 1) (2 * k + 2)) (cfg_A (4 * k + 7) 0)
step_R8
    (k : ℕ) : ∃ cfg', ReachesPlus target (cfg_A (2 * k + 1) (2 * k + 3)) cfg' ∧ (step target cfg').isNone
step_R9
    (k : ℕ) : ReachesPlus target (cfg_A (2 * k + 1) (2 * k + 4)) (cfg_A (4 * k + 5) 0)
step_R10
    (k c : ℕ) : ReachesPlus target (cfg_A (2 * k + 1) (2 * k + 5 + c)) (cfg_A (4 * k + 7) c)
next_step_some
    ∀ s s', next s = some s' → ReachesPlus target (encode s) (encode s')
next_step_none_plus
    ∀ s, next s = none → ∃ cfg', ReachesPlus target (encode s) cfg' ∧ (step target cfg').isNone
step_A
    (a b : ℕ) : ∃ cfg', ReachesPlus target (cfg_A a b) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 1 A> 1 1 1 1 0` | 16 | 1 of 6 cells wrong, 811 times | `step_R8`, `next_step_none_plus` |
| `0 1 1 1 A> 1 1 1 1 1 1 0` | 32 | 1 of 10 cells wrong, 810 times | `step_R8`, `next_step_none_plus` |
| `0 1 1 1 1 1 A> 1 1 1 1 1 1 1 1 0` | 52 | 1 of 14 cells wrong, 803 times | `step_R8`, `next_step_none_plus` |
| `0 1 1 1 1 1 1 1 A> 1 1 1 1 1 1 1 1 1 1 0` | 76 | 1 of 18 cells wrong, 802 times | `step_R8` |
| `0 1 1 1 1 1 1 1 1 1 A> 1 1 1 1 1 1 1 1 1 1 1 1 0` | 104 | 1 of 22 cells wrong, 794 times | `step_R8` |
| `011111111111 A> 111111111111110` | 136 | 1 of 26 cells wrong, 793 times | `step_R8` |
| `01111111111111 A> 11111111111111110` | 172 | 1 of 30 cells wrong, 784 times | `step_R8` |
| `0111111111111111 A> 1111111111111111110` | 212 | 1 of 34 cells wrong, 784 times | `step_R8` |

22 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "Event maps with a counter run-out": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 8073](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L8073): proved to halt together with `1RB1RE_0LC0RE_1RD1LC_---1LA_1RA0LF_0RC1LE`
- [verify/RWLAccHaltv1.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWLAccHaltv1.v): the same table started in another state.

## Wiki and community tracker

- Wiki: **potential Cryptid**, chaotic, similar to BMO1.
- Wiki pages that name it (export of 17 November 2026): [1RB1RF 0LC0RF 1RD1LC ---0LE 0RC1LF 1RA0LE](https://wiki.bbchallenge.org/wiki/1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)).
- Tracker class: Cubic Mess, listed as a cryptid.
- Tracker note: Simualted to 2.8e13 rule steps, hasn't halted yet, Part of Category 1
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 159,383,551 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^32.2 steps (trusted).
- We have our own proved map: `lean/Phases.lean` (state frame map (2–3 per tag), halts when see Phases.lean).
