# What others know about 1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_HHH1RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_HHH1RC.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Single-Base Exponential Cascade. Their stated simulation reach: 10^901.1 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 20 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout
> `1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC`
> (see <https://wiki.bbchallenge.org/wiki/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC>)
> (`1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC`, `suspect_25`, TMBR August 2025).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration
> family
> $$A(a, b) := 0^\infty\,{<}\mathrm{C}\,(10)^a\,110\,(10)^b\,0^\infty$$
> at $A(2, 0)$ in 15 steps. Together with the auxiliary family
> $$B(a, b, c) := 0^\infty\,{<}\mathrm{C}\,(10)^a\,110\,(10)^b\,110\,(1010)^c\,0^\infty,$$
> every configuration advances via 7 exact Collatz-like macro-transitions, and every $B(a, b, c)$
> collapses back to $A(2, b')$ in finitely many macro-steps.
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> A(a, b)    = 0^inf <C (10)^a 110 (10)^b 0^inf
> B(a, b, c) = 0^inf <C (10)^a 110 (10)^b 110 (1010)^c 0^inf
>
> A(a, a+d+1)   -> A(2a+2, d)
> A(a, a)       -> Halt
> A(b+2m+1, b)  -> A(2m+2, 2b+2)
> A(b+2m+2, b)  -> B(2, 2m+1, b+1)
>
> B(a, a+d+1, c) -> B(2a+2, d, c)
> B(a, a, c)     -> A(2, 4a+2c+6)
> B(b+k+1, b, c) -> A(2, 2(b+k+1)+2c+2)
>
> Start: A(2, 0), reached after 15 raw TM steps
> ```
>
> ## High-Level Collatz-like Acceleration
>
> Writing $a = 2k + 2$ ($k \ge 0$), eliminating the auxiliary family $B(a, b, c)$ via `evalB`, and
> contracting the $a < b$ phases of both $A$ and $B$ via `drainA` yields a single-family, 2-counter
> map $T$ on $A(k, b) := A(2k + 2, b) = 0^\infty \ \mathrm{C}{>} \ 0 \ (10)^{2k+2} \ 110 \ (10)^b \
> 0^\infty$ starting at $A(0, 0)$:
>
> $$
> T(A(k, b)) = \begin{cases}
>   T(A(2k+2, b - 2k - 3)) & \text{if } 2k + 2 < b, \\
>   \text{Halt} & \text{if } 2k + 2 = b, \\
>   A\bigl(\lfloor (2k + 1 - b) / 2 \rfloor,\ 2b + 2\bigr)
>     & \text{if } 2k + 2 > b \text{ and } 2k + 1 - b \text{ is even}, \\
>   B\bigl(2,\ 2\lfloor (2k + 1 - b) / 2 \rfloor + 1,\ b + 1\bigr)
>     & \text{if } 2k + 2 > b \text{ and } 2k + 1 - b \text{ is odd},
> \end{cases}
> $$
>
> where $B(a, b, c)$ evaluates to $A(0, b')$ via:
>
> $$
> B(a, b, c) = \begin{cases}
>   B(2a + 2, b - a - 1, c) & \text{if } a < b, \\
>   A(0, 4a + 2c + 6) & \text{if } a = b, \\
>   A(0, 2a + 2c + 2) & \text{if } a > b.
> \end{cases}
> $$

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_A
    ReachesStar target (init []) (cfg_A 2 0)
sweep_C_right
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C l (append (b01 ^ k) r)) (Cfg.headRight C (append (b10 ^ k) l) r)
sweep_A_right
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A l (append (b01 ^ k) r)) (Cfg.headRight A (append (b01 ^ k) l) r)
sweep_A_left
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A (append (b01 ^ k) l) (ListBlank.cons 1 r)) (Cfg.headRight A l (ListBlank.cons 1 (append (b10 ^ k) r)))
sweep_C_left
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C (append ([0101] ^ k) l) (ListBlank.cons 1 r)) (Cfg.headRight C l (ListBlank.cons 1 (append ([1010] ^ k) r)))
sweep_C_left_11
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C (append [11] (append (b01 ^ k) l)) (ListBlank.cons 1 r)) (Cfg.headRight C (append [11] l) (ListBlank.cons 1 (append (b10 ^ k) r)))
step_T1
    (i : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight A (append [1] l) (append (b01 ^ (2 * i + 1)) (ListBlank.cons 0 (ListBlank.cons 0 r)))) (Cfg.headRight A (append [0] l) (append (b01 ^ (2 * i + 2)) r))
step_T2
    (i : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight A (append [00] l) (append (b01 ^ (2 * i + 2)) (ListBlank.cons 1 (ListBlank.cons 0 r)))) (Cfg.headRight A l (append (b01 ^ (2 * i + 3)) (ListBlank.cons 0 (ListBlank.cons 0 r))))
step_T1_blank
    (i : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight A default (append (b01 ^ (2 * i + 1)) (ListBlank.cons 0 (ListBlank.cons 0 r)))) (Cfg.headRight C default (ListBlank.cons 0 (append (b10 ^ (2 * i + 2)) (ListBlank.cons 1 r))))
step_E2
    (p : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight A default (append (b01 ^ (2 * p + 2)) (ListBlank.cons 0 (ListBlank.cons 0 r)))) (Cfg.headRight C default (ListBlank.cons 0 (append (b10 ^ 2) (ListBlank.cons 1 (append (b10 ^ (2 * p + 2)) (ListBlank.cons 1 r))))))
step_E1A_zero
    (i : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight A default (append (b01 ^ (2 * i + 2)) (ListBlank.cons 0 (ListBlank.cons 0 r)))) (Cfg.headRight A default (append (b01 ^ 1) (ListBlank.cons 0 (ListBlank.cons 0 (append (b10 ^ (2 * i + 2)) (ListBlank.cons 1 r))))))
step_E1A_succ
    (j i : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight A (append [0] (append (b01 ^ (j + 1)) default)) (append (b01 ^ (2 * i + 2)) (ListBlank.cons 0 (ListBlank.cons 0 r)))) (Cfg.headRight A default (append (b01 ^ (j + 2)) (ListBlank.cons 0 (ListBlank.cons 0 (append (b10 ^ (2 * i + 2)) (ListBlank.cons 1 r))))))
step_E1B
    (i : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight A (append [0] l) (append (b01 ^ (2 * i + 2)) (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0 r))))) (Cfg.headLeft A l (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 0 (append (b10 ^ (2 * i + 1)) (ListBlank.cons 1 (ListBlank.cons 0 r))))))))
step_Z
    (i : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight A (append [1] l) (append (b01 ^ (2 * i + 2)) (ListBlank.cons 0 (ListBlank.cons 0 r)))) (Cfg.headLeft A l (ListBlank.cons 1 (ListBlank.cons 0 (append (b10 ^ (2 * i + 2)) (ListBlank.cons 1 r)))))
entry_succ
    (a : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight C default (ListBlank.cons 0 (append (b10 ^ (a + 1)) (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0 r)))))) (Cfg.headRight A (append [1] (append (b01 ^ a) default)) (append (b01 ^ 1) (ListBlank.cons 0 (ListBlank.cons 0 r))))
entry_zero
    (r : tape) : ReachesPlus target (Cfg.headRight C default (ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0 r))))) (Cfg.headRight A default (append (b01 ^ 1) (ListBlank.cons 0 (ListBlank.cons 0 r))))
step_ZB
    (i c : ℕ) : ReachesPlus target (Cfg.headRight C default (ListBlank.cons 0 (append (b10 ^ (2 * i + 2)) (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0 (append (b10 ^ (2 * c)) default)))))))) (Cfg.headRight A (append [1] (append (b01 ^ (2 * i + 1)) default)) (append (b01 ^ (2 * c + 2)) default))
halt_reach
    (n : ℕ) : ReachesPlus target (Cfg.headRight C default (append (b01 ^ (n + 1)) default)) (cfg_halt n)
step_T12_base
    (i : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight A (append [1] default) (append (b01 ^ (2 * i + 1)) (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 0 r)))))) (Cfg.headRight A default (append (b01 ^ (2 * (i + 1) + 1)) (ListBlank.cons 0 (ListBlank.cons 0 r))))
step_T12_succ
    (k i : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight A (append [1] (append (b01 ^ (k + 1)) default)) (append (b01 ^ (2 * i + 1)) (ListBlank.cons 0 (ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 0 r)))))) (Cfg.headRight A (append [1] (append (b01 ^ k) default)) (append (b01 ^ (2 * (i + 1) + 1)) (ListBlank.cons 0 (ListBlank.cons 0 r))))
step_T12_iter
    (j k i : ℕ) (r : tape) : ReachesStar target (Cfg.headRight A (append [1] (append (b01 ^ (k + j)) default)) (append (b01 ^ (2 * i + 1)) (ListBlank.cons 0 (ListBlank.cons 0 (append (b10 ^ j) r))))) (Cfg.headRight A (append [1] (append (b01 ^ k) default)) (append (b01 ^ (2 * (i + j) + 1)) (ListBlank.cons 0 (ListBlank.cons 0 r))))
phase1_le
    (a d : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight C default (ListBlank.cons 0 (append (b10 ^ a) (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0 (append (b10 ^ (a + d)) r))))))) (Cfg.headRight C default (ListBlank.cons 0 (append (b10 ^ (2 * a + 2)) (ListBlank.cons 1 (append (b10 ^ d) r)))))
phase1_gt
    (b k : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight C default (ListBlank.cons 0 (append (b10 ^ (b + k + 1)) (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0 (append (b10 ^ b) r))))))) (Cfg.headRight A (append [0] (append (b01 ^ k) default)) (append (b01 ^ (2 * b + 2)) r))
step_Z_succ
    (k i : ℕ) : ReachesPlus target (Cfg.headRight A (append [1] (append (b01 ^ (k + 1)) default)) (append (b01 ^ (2 * i + 2)) default)) (Cfg.headRight A (append [1] (append (b01 ^ k) default)) (append (b01 ^ (2 * (i + 1) + 2)) default))
step_Z_iter
    (k i : ℕ) : ReachesStar target (Cfg.headRight A (append [1] (append (b01 ^ k) default)) (append (b01 ^ (2 * i + 2)) default)) (Cfg.headRight A (append [1] default) (append (b01 ^ (2 * (i + k) + 2)) default))
step_Z_base
    (i : ℕ) : ReachesPlus target (Cfg.headRight A (append [1] default) (append (b01 ^ (2 * i + 2)) default)) (Cfg.headRight A default (append (b01 ^ (2 * (i + 1) + 2)) (ListBlank.cons 0 (ListBlank.cons 0 default))))
step_E1A_all
    (k b : ℕ) : ReachesPlus target (Cfg.headRight A (append [0] (append (b01 ^ k) default)) (append (b01 ^ (2 * b + 2)) default)) (Cfg.headRight A default (append (b01 ^ (k + 1)) (ListBlank.cons 0 (ListBlank.cons 0 (append (b10 ^ (2 * b + 2)) (ListBlank.cons 1 default))))))
step_E2_to_A
    (p : ℕ) : ReachesPlus target (Cfg.headRight A default (append (b01 ^ (2 * p + 2)) (ListBlank.cons 0 (ListBlank.cons 0 default)))) (cfg_A 2 (2 * p + 2))
rule_A_lt
    (a d : ℕ) : ReachesPlus target (cfg_A a (a + d + 1)) (cfg_A (2 * a + 2) d)
rule_A_eq_halt
    (a : ℕ) : ∃ cfg', ReachesPlus target (cfg_A a a) cfg' ∧ (step target cfg').isNone
rule_A_gt_odd
    (b m : ℕ) : ReachesPlus target (cfg_A (b + 2 * m + 1) b) (cfg_A (2 * m + 2) (2 * b + 2))
rule_A_gt_even
    (b m : ℕ) : ReachesPlus target (cfg_A (b + (2 * m + 1) + 1) b) (cfg_B 2 (2 * m + 1) (b + 1))
rule_B_lt
    (a d c : ℕ) : ReachesPlus target (cfg_B a (a + d + 1) c) (cfg_B (2 * a + 2) d c)
rule_B_eq
    (a c : ℕ) : ReachesPlus target (cfg_B a a c) (cfg_A 2 (4 * a + 2 * c + 6))
rule_B_gt
    (b k c : ℕ) : ReachesPlus target (cfg_B (b + k + 1) b c) (cfg_A 2 (2 * (b + k + 1) + 2 * c + 2))
step_B_reaches_A
    (b a c : ℕ) : ∃ b', ReachesPlus target (cfg_B a b c) (cfg_A 2 b')
step_A_all
    (a b : ℕ) : ∃ cfg', ReachesPlus target (cfg_A a b) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 C> 0 1 1 0 0 0` | 19 | 1 of 7 cells wrong, once; always the cell 1 to the left | `rule_A_eq_halt` |
| `0 0 C> 0 1 0 1 1 0 1 0 0 0` | 57 | 2 of 11 cells wrong, 353 times | `rule_A_eq_halt` |
| `0 0 C> 0 1 0 1 0 1 1 0 1 0 1 0 0 0` | 115 | 1 of 15 cells wrong, 49 times | `rule_A_eq_halt` |
| `0 0 C> 0 1 0 1 0 1 0 1 1 0 1 0 1 0 1 0 0 0` | 193 | 1 of 19 cells wrong, once; always the cell 1 to the left | `rule_A_eq_halt` |
| `0 0 C> 0 1 0 1 0 1 0 1 0 1 1 0 1 0 1 0 1 0 1 0 0 0` | 291 | 2 of 23 cells wrong, 299 times | `rule_A_eq_halt` |
| `00 C> 01010101010110101010101000` | 409 | 1 of 27 cells wrong, once; always the cell 1 to the left | `rule_A_eq_halt` |
| `00 C> 010101010101011010101010101000` | 547 | 1 of 31 cells wrong, 46 times | `rule_A_eq_halt` |
| `00 C> 0101010101010101101010101010101000` | 705 | 2 of 35 cells wrong, 250 times | `rule_A_eq_halt` |

22 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "DeepMind's map reaches A(a, a)": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Wiki: pseudorandom spaces on the right, possibly fractal (N1vi; runs by Robin Rovenszky).
- Wiki pages that name it (export of 17 November 2026): [1RB1LE 1LC0RA 0RF0LD 1LE1LA 1RC0LB ---1RC](https://wiki.bbchallenge.org/wiki/1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC).
- Tracker class: Quadratic Mess, listed as a cryptid.
- Tracker note: Very strange machine
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 425,983 macro steps (200 seconds, 25 December 2026), no halt. The largest number in its state then had 357 digits (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^354.0 steps (trusted).
- DeepMind states a deeper reach (10^901.1).
