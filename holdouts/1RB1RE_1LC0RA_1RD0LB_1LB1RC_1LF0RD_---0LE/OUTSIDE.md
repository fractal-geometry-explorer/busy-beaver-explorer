# What others know about 1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_HHH0LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_HHH0LE.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Lucy's Moonlight. Their stated simulation reach: 10^40,749 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their contracted map `highLevelNext`. The first 18 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout
> `1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE`
> (see <https://wiki.bbchallenge.org/wiki/1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE>)
> (`1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE`, `suspect_13`, redirects to **BMO5**).
>
> Starting from the blank tape (`init []`), the trajectory reaches the three-family canonical
> configuration system
> $$\begin{aligned}
> C_1(a) &:= 0^\infty\,1^{a+1}\,\mathrm{C}{>}\,0^\infty, \\
> D(a, b, c) &:= 0^\infty\,1^b\,(10)^{a+1}\,\mathrm{D}{>}\,(01)^{c+1}\,0^\infty, \\
> C_2(a, b) &:= 0^\infty\,1^{a+1}\,\mathrm{C}{>}\,1101\,(01)^b\,0^\infty
> \end{aligned}$$
> at $C_1(3)$ in 8 steps, and every configuration in $\{C_1, D, C_2\}$ advances in `ReachesPlus`
> either to another configuration in $\{C_1, D, C_2\}$ or to a halting configuration.
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> C1(a)       = 0^inf 1^{a+1} C> 0^inf
> D(a, b, c)  = 0^inf 1^b (10)^{a+1} D> (01)^{c+1} 0^inf
> C2(a, b)    = 0^inf 1^{a+1} C> 1101 (01)^b 0^inf
>
> C1(0)             -> Halt
> C1(1)             -> C2(1, 0)
> C1(a + 2)         -> D(0, a, 1)
>
> C2(0, b)          -> C1(2b + 7)
> C2(1, b)          -> C1(2b + 9)
> C2(a + 2, b)      -> C2(a, b + 2)
>
> D(a, 0, 0)        -> C2(2a + 1, 1)
> D(a, 1, 0)        -> C2(2a + 3, 0)
> D(a, 2, 0)        -> C2(2a + 5, 0)
> D(a, 3, 0)        -> Halt
> D(a, 4, 0)        -> Halt
> D(a, 5, 0)        -> C2(1, a + 3)
> D(a, b + 6, 0)    -> D(0, b, a + 4)
> D(a, 0, c + 1)    -> C2(2a + 3, c)
> D(a, 1, c + 1)    -> D(a + 1, 0, c)
> D(a, b + 2, c + 1)-> D(a + 2, b, c)
>
> Start: C1(3), reached after 8 raw TM steps
> ```
>
> ## High-Level Collatz-like Acceleration
>
> Contracting the $C_2(a, b) \to^* C_1(2a + 2b + 7)$ sweep and evaluating the $D(a, b, c)$ diagonal
> drain $k = \min(\lfloor b/2 \rfloor, c)$ across cycles $D(a, b + 6, 0) \to D(0, b, a + 4)$
> (which strictly decrease $b$) reduces the entire three-family system to a **single-counter**
> Collatz-like map on $C(a) := C_1(a)$ starting at $C(3)$:
> - $C(0) \to \text{Halt}$, $C(1) \to C(9)$, and $C(a + 2) \to \mathrm{evalD0}(a, 1)$.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_C1 3)
shift_A_right
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A l (append ([01] ^ k) r)) (Cfg.headRight A (append ([01] ^ k) l) r)
shift_C_right_pair
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C l (append ([01] ^ k) r)) (Cfg.headRight C (append ([11] ^ k) l) r)
shift_C_right
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C l (append ([01] ^ k) r)) (Cfg.headRight C (append ([1] ^ (2 * k)) l) r)
shift_C_left
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C (append ([01] ^ k) l) (append [11] r)) (Cfg.headRight C l (append [11] (append ([01] ^ k) r)))
shift_F_left
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight F (append ([01] ^ k) l) (append [11] r)) (Cfg.headRight F l (append [11] (append ([01] ^ k) r)))
step_C1_0
    ∃ cfg', ReachesPlus target (cfg_C1 0) cfg' ∧ (step target cfg').isNone
step_C1_1
    ReachesPlus target (cfg_C1 1) (cfg_C2 1 0)
step_C1_ge2
    (a : ℕ) : ReachesPlus target (cfg_C1 (a + 2)) (cfg_D 0 a 1)
step_C1
    (a : ℕ) : ∃ cfg', ReachesPlus target (cfg_C1 a) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
sweep_C2_base
    (l : tape) (b : ℕ) : ReachesPlus target (Cfg.headRight C (append [1] l) (append [1101] (append ([01] ^ b) default))) (Cfg.headRight C (append [0] l) (append [11] (append ([01] ^ (b + 2)) default)))
step_C2_0
    (b : ℕ) : ReachesPlus target (cfg_C2 0 b) (cfg_C1 (2 * b + 7))
step_C2_1
    (b : ℕ) : ReachesPlus target (cfg_C2 1 b) (cfg_C1 (2 * b + 9))
step_C2_ge2
    (a b : ℕ) : ReachesPlus target (cfg_C2 (a + 2) b) (cfg_C2 a (b + 2))
step_C2
    (a b : ℕ) : ∃ cfg', ReachesPlus target (cfg_C2 a b) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
drain_D_left
    (a : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight D (append [01] (append ([01] ^ a) l)) (append [01] r)) (Cfg.headRight C l (append [11] (append ([01] ^ a) (append [11] r))))
sweep_D_b0
    (a : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight D (append [01] (append ([01] ^ a) default)) (append [01] r)) (Cfg.headRight C (append ([1] ^ (2 * (a + 2))) default) (append [11] r))
step_D_b0_c0
    (a : ℕ) : ReachesPlus target (cfg_D a 0 0) (cfg_C2 (2 * a + 1) 1)
step_D_b0_csucc
    (a c : ℕ) : ReachesPlus target (cfg_D a 0 (c + 1)) (cfg_C2 (2 * a + 3) c)
bounce_D_succ
    (a : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight D (append [01] (append ([01] ^ a) (append [1] l))) (append [01] r)) (Cfg.headRight D (append [01] (append ([01] ^ (a + 1)) (append [0] l))) r)
step_D_b1_csucc
    (a c : ℕ) : ReachesPlus target (cfg_D a 1 (c + 1)) (cfg_D (a + 1) 0 c)
step_D_b_ge2_csucc
    (a b c : ℕ) : ReachesPlus target (cfg_D a (b + 2) (c + 1)) (cfg_D (a + 2) b c)
finish_D_empty_default
    (k : ℕ) : ReachesPlus target (Cfg.headRight D (append [01] (append ([01] ^ k) default)) default) (cfg_C2 (2 * k + 1) 0)
step_D_b1_c0
    (a : ℕ) : ReachesPlus target (cfg_D a 1 0) (cfg_C2 (2 * a + 3) 0)
step_D_b2_c0
    (a : ℕ) : ReachesPlus target (cfg_D a 2 0) (cfg_C2 (2 * a + 5) 0)
finish_D_empty_succ
    (k : ℕ) (l : tape) : ReachesPlus target (Cfg.headRight D (append [01] (append ([01] ^ k) (append [1] l))) default) (Cfg.headRight F (append [0] l) (append [11] (append ([01] ^ (k + 1)) default)))
sweep_D_ge3_c0
    (a : ℕ) (l : tape) : ReachesPlus target (Cfg.headRight D (append [01] (append ([01] ^ a) (append [111] l))) (append [01] default)) (Cfg.headRight F (append [0] l) (append [11] (append ([01] ^ (a + 3)) default)))
step_D_b3_c0
    (a : ℕ) : ∃ cfg', ReachesPlus target (cfg_D a 3 0) cfg' ∧ (step target cfg').isNone
step_D_b4_c0
    (a : ℕ) : ∃ cfg', ReachesPlus target (cfg_D a 4 0) cfg' ∧ (step target cfg').isNone
step_D_b5_c0
    (a : ℕ) : ReachesPlus target (cfg_D a 5 0) (cfg_C2 1 (a + 3))
step_D_b_ge6_c0
    (a b : ℕ) : ReachesPlus target (cfg_D a (b + 6) 0) (cfg_D 0 b (a + 4))
step_D
    (a b c : ℕ) : ∃ cfg', ReachesPlus target (cfg_D a b c) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 1 C> 0 0 0` | 9 | 2 of 5 cells wrong, 90 times | `step_C1_0` |
| `0 1 1 1 1 0 D> 0 1 0 0` | 32 | 1 of 9 cells wrong, once; always the cell 3 to the right | `step_D_b3_c0` |
| `0 1 1 1 1 0 1 0 D> 0 1 0 0` | 42 | 2 of 11 cells wrong, 19 times | `step_D_b3_c0` |
| `0 0 1 1 1 1 1 0 D> 0 1 0 0` | 34 | 2 of 11 cells wrong, 2 times | `step_D_b4_c0` |
| `0 1 1 1 1 0 1 0 1 0 D> 0 1 0 0` | 52 | 1 of 13 cells wrong, 18 times | `step_D_b3_c0` |
| `0 0 1 1 1 1 1 0 1 0 D> 0 1 0 0` | 44 | 3 of 13 cells wrong, 101 times | `step_D_b4_c0` |
| `0 1 1 1 1 0 1 0 1 0 1 0 D> 0 1 0 0` | 62 | 2 of 15 cells wrong, 18 times | `step_D_b3_c0` |
| `0 0 1 1 1 1 1 0 1 0 1 0 D> 0 1 0 0` | 54 | 2 of 15 cells wrong, 18 times | `step_D_b4_c0` |

53 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "The orbit of 1 hits a threshold": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Wiki: **BMO5, started in D**, the table of BMO5 (1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE) started in state D; its wiki page redirects there (mxdys, August 2024).
- Wiki pages that name it (export of 17 November 2026): [1RB0LD 1LC0RA 1RA1LB 1LA1LE 1RF0LC ---0RE](https://wiki.bbchallenge.org/wiki/1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE).
- Tracker class: Quadratic Mess, listed as a cryptid.
- Tracker note: Potential cryptid, Part of Category 1. BMO 5 (Starting from state D)
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 20,479 macro steps (200 seconds, 25 December 2026), no halt. The largest number in its state then had 4,120 digits (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^4,117 steps (trusted).
- DeepMind states a deeper reach (10^40,749).
- We have our own proved map: `lean/Phase1.lean` (state n, halts when ph hits K = 2, m = 0).
