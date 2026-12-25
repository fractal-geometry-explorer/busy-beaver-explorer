# What others know about 1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RCHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RCHHH.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Lucy's Moonlight. Their stated simulation reach: 10^10.3 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver `1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---` (`suspect_47`, listed on
> [`User:RobinCodes/Next_Steps`](https://wiki.bbchallenge.org/wiki/User:RobinCodes/Next_Steps))
> `1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---`.
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$C(m, k, b) := 0^\infty\,1^m\,(10)^k\,\mathrm{C}{>}\,1^b\,0^\infty$$
> at $C(0, 0, 2)$ in 2 steps, and every $C(m, k, b)$ advances in `ReachesPlus` either to another
> $C(m', k', b')$ or to a halting configuration (when $m = 2$, $k = 0$, and $b \ge 2$).
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> C(m, k, b) = 0^inf 1^m (10)^k C> 1^b 0^inf
>
> C(m, k, 0)         -> C(m+1, 0, 2k+2)
> C(0, k, 1)         -> C(2k+3, 0, 2)
> C(0, k, b+2)       -> C(2k+2, 1, b)
> C(1, 0, b+1)       -> C(0, 0, b+3)
> C(1, k+1, 1)       -> C(2k+7, 0, 2)
> C(1, k+1, b+2)     -> C(2k+6, 1, b)
> C(2, 0, 1)         -> C(0, 1, 0)
> C(2, 0, b+2)       -> Halt
> C(2, 1, b+1)       -> C(0, 1, b+1)
> C(2, k+2, 1)       -> C(2k+7, 0, 2)
> C(2, k+2, b+2)     -> C(2k+6, 1, b)
> C(m+3, k, b+1)     -> C(m, k+2, b)
>
> Start: C(0, 0, 2), reached after 2 raw TM steps
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_C 0 0 2)
shift_A_01
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A l (append ([01] ^ k) r)) (Cfg.headRight A (append ([11] ^ k) l) r)
shift_A_01_ones
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A l (append ([01] ^ k) r)) (Cfg.headRight A (append ([1] ^ (2 * k)) l) r)
shift_C_10_to_11
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C (append [1] (append ([01] ^ k) l)) (append [1] r)) (Cfg.headRight C (append [1] l) (append [1] (append ([11] ^ k) r)))
shift_C_10_left
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C (append ([01] ^ k) l) (append [1] r)) (Cfg.headRight C l (append [1] (append ([01] ^ k) r)))
shift_C_01_right
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C l (append ([01] ^ k) r)) (Cfg.headRight C (append ([01] ^ k) l) r)
step_D_zero
    (a : ℕ) : ReachesPlus target (Cfg.headRight D default (append ([01] ^ (a + 1)) default)) (cfg_C (2 * a + 3) 0 2)
step_D_succ
    (a b : ℕ) : ReachesPlus target (Cfg.headRight D default (append ([01] ^ (a + 1)) (append ([1] ^ (b + 1)) default))) (cfg_C (2 * a + 2) 1 b)
step_C_b0
    (m k : ℕ) : ReachesPlus target (cfg_C m k 0) (cfg_C (m + 1) 0 (2 * k + 2))
step_C_m3
    (m k b : ℕ) : ReachesPlus target (cfg_C (m + 3) k (b + 1)) (cfg_C m (k + 2) b)
step_C_m0_b1
    (k : ℕ) : ReachesPlus target (cfg_C 0 k 1) (cfg_C (2 * k + 3) 0 2)
step_C_m0_b2
    (k b : ℕ) : ReachesPlus target (cfg_C 0 k (b + 2)) (cfg_C (2 * k + 2) 1 b)
step_C_m1_k0
    (b : ℕ) : ReachesPlus target (cfg_C 1 0 (b + 1)) (cfg_C 0 0 (b + 3))
turnaround_m1_k1
    (k : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight C (append ([1] ^ 1) default) (append [1] (append ([01] ^ (k + 1)) r))) (Cfg.headRight D default (append ([01] ^ (k + 3)) r))
step_C_m1_k1_b1
    (k : ℕ) : ReachesPlus target (cfg_C 1 (k + 1) 1) (cfg_C (2 * k + 7) 0 2)
step_C_m1_k1_b2
    (k b : ℕ) : ReachesPlus target (cfg_C 1 (k + 1) (b + 2)) (cfg_C (2 * k + 6) 1 b)
step_C_m2_k0_b1
    ReachesPlus target (cfg_C 2 0 1) (cfg_C 0 1 0)
step_C_m2_k0_b2_halt
    (b : ℕ) : ∃ cfg', ReachesPlus target (cfg_C 2 0 (b + 2)) cfg' ∧ (step target cfg').isNone
step_C_m2_k1
    (b : ℕ) : ReachesPlus target (cfg_C 2 1 (b + 1)) (cfg_C 0 1 (b + 1))
turnaround_m2_k2
    (k : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight C (append ([1] ^ 2) default) (append [1] (append ([01] ^ (k + 2)) r))) (Cfg.headRight D default (append ([01] ^ (k + 3)) r))
step_C_m2_k2_b1
    (k : ℕ) : ReachesPlus target (cfg_C 2 (k + 2) 1) (cfg_C (2 * k + 7) 0 2)
step_C_m2_k2_b2
    (k b : ℕ) : ReachesPlus target (cfg_C 2 (k + 2) (b + 2)) (cfg_C (2 * k + 6) 1 b)
step_C
    (m k b : ℕ) : ∃ cfg', ReachesPlus target (cfg_C m k b) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 1 1 C> 1 1` | 7 | 1 of 4 cells wrong, 184,290 times | `step_C_m2_k0_b2_halt` |

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "DeepMind's map visits m = 3b + 1": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/CubicCap.v, line 1678](https://github.com/ccz181078/busycoq/blob/2e09779/verify/CubicCap.v#L1678)
- [verify/Eqv_v2.v, line 3140](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L3140): proved to halt together with `1RB1LD_1RC0LE_1LA1RB_0LA0LB_0RE1RF_0RA---`
- [verify/RWLAccHaltv1.v](https://github.com/ccz181078/busycoq/blob/2e09779/verify/RWLAccHaltv1.v): the same table started in another state.

## Wiki and community tracker

- Tracker class: Cubic Mess, listed as a cryptid.
- Tracker note: Part of Category 1
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 234,881,023 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^40.0 steps (trusted).
