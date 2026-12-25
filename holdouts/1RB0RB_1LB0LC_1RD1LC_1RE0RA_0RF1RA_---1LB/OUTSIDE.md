# What others know about 1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_HHH1LB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_HHH1LB.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Hydra / Antihydra. Their stated simulation reach: 10^38,315 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB`
> (`1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB`, `suspect_15`; see
> <https://wiki.bbchallenge.org/wiki/1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB>).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$D(a, b, c) := 0^\infty\,1^{a+1}\,\mathrm{D}{>}\,1^b\,0\,1^c\,0^\infty$$
> at $D(0, 0, 1)$ in 4 steps and $D(0, 3, 1)$ in 13 steps, and every $D(a, b, c)$ advances in
> `ReachesPlus` either to another $D(a', b', c')$ or to a halting configuration (when $b \equiv 0
> \pmod 3$ and $c = 0$).
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> D(a, b, c) = 0^inf 1^{a+1} D> 1^b 0 1^c 0^inf
>
> D(a, 0, 1)       -> D(0, a+3, 1)
> D(a, 0, 2)       -> D(0, a+2, 2)
> D(a, 0, c+3)     -> D(a+3, 0, c)
> D(a, 2, c)       -> D(0, a, c+3)
> D(a, 3k, 0)      -> Halt
> D(a, 3k+3, c+1)  -> D(a+1, 3k+1, c+2)
> D(a, 3k+1, 0)    -> D(a+1, 3k, 1)
> D(a, 3k+1, c+1)  -> D(a+1, 3k+1, c)
> D(a, 3k+5, c)    -> D(a+1, 3k+2, c+2)
>
> Start: D(0, 3, 1), reached after 13 raw TM steps
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_D 0 3 1)
shift_C_1
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C (append ([1] ^ k) l) (append [1] r)) (Cfg.headRight C l (append [1] (append ([1] ^ k) r)))
sweep_left_C
    (k : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight C (append ([1] ^ k) (append [0] l)) (append [1] r)) (Cfg.headRight D (append [1] l) (append ([1] ^ (k + 1)) r))
sweep_left_C_default
    (k : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight C (append ([1] ^ k) default) (append [1] r)) (Cfg.headRight D (append [1] default) (append ([1] ^ (k + 1)) r))
step_D_b0_c0
    (a : ℕ) : ∃ cfg', ReachesPlus target (cfg_D a 0 0) cfg' ∧ (step target cfg').isNone
step_D_b0_c1
    (a : ℕ) : ReachesPlus target (cfg_D a 0 1) (cfg_D 0 (a + 3) 1)
step_D_b0_c2
    (a : ℕ) : ReachesPlus target (cfg_D a 0 2) (cfg_D 0 (a + 2) 2)
step_D_b0_add3
    (a c : ℕ) : ReachesPlus target (cfg_D a 0 (c + 3)) (cfg_D (a + 3) 0 c)
step_D_b1_c0
    (a : ℕ) : ReachesPlus target (cfg_D a 1 0) (cfg_D (a + 1) 0 1)
step_D_b1_succ
    (a c : ℕ) : ReachesPlus target (cfg_D a 1 (c + 1)) (cfg_D (a + 1) 1 c)
step_D_b2
    (a c : ℕ) : ReachesPlus target (cfg_D a 2 c) (cfg_D 0 a (c + 3))
step_D_b_add3
    (a b c : ℕ) : ReachesPlus target (cfg_D a (b + 3) c) (cfg_E a 0 b c)
step_E_b0_c0
    (a d : ℕ) : ∃ cfg', ReachesPlus target (cfg_E a d 0 0) cfg' ∧ (step target cfg').isNone
step_E_b0_succ
    (a d c : ℕ) : ReachesPlus target (cfg_E a d 0 (c + 1)) (cfg_D (a + 1) (d + 1) (c + 2))
step_E_b1_c0
    (a d : ℕ) : ReachesPlus target (cfg_E a d 1 0) (cfg_D (a + 1) (d + 3) 1)
step_E_b1_succ
    (a d c : ℕ) : ReachesPlus target (cfg_E a d 1 (c + 1)) (cfg_D (a + 1) (d + 4) c)
step_E_b2
    (a d c : ℕ) : ReachesPlus target (cfg_E a d 2 c) (cfg_D (a + 1) (d + 2) (c + 2))
step_E_b_add3
    (a d b c : ℕ) : ReachesPlus target (cfg_E a d (b + 3) c) (cfg_E a (d + 3) b c)
shift_E_b_mul3
    (k a d r c : ℕ) : ReachesStar target (cfg_E a d (3 * k + r) c) (cfg_E a (d + 3 * k) r c)
step_D_b_3k3_c0
    (a k : ℕ) : ∃ cfg', ReachesPlus target (cfg_D a (3 * k + 3) 0) cfg' ∧ (step target cfg').isNone
step_D_b_3k3_succ
    (a k c : ℕ) : ReachesPlus target (cfg_D a (3 * k + 3) (c + 1)) (cfg_D (a + 1) (3 * k + 1) (c + 2))
step_D_b_3k4_c0
    (a k : ℕ) : ReachesPlus target (cfg_D a (3 * k + 1 + 3) 0) (cfg_D (a + 1) (3 * k + 3) 1)
step_D_b_3k4_succ
    (a k c : ℕ) : ReachesPlus target (cfg_D a (3 * k + 1 + 3) (c + 1)) (cfg_D (a + 1) (3 * k + 4) c)
step_D_b_3k5
    (a k c : ℕ) : ReachesPlus target (cfg_D a (3 * k + 2 + 3) c) (cfg_D (a + 1) (3 * k + 2) (c + 2))
step_D
    (a b c : ℕ) : ∃ cfg', ReachesPlus target (cfg_D a b c) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `E> 0 0` | 1 | 1 of 1 cells wrong, 10,787 times | `step_E_b0_c0` |
| `D> 0 0 0` | 2 | 1 of 2 cells wrong, 46,204 times | `step_D_b0_c0` |
| `D> 1 1 1 0 0` | 6 | 1 of 4 cells wrong, 127 times | `step_D_b_3k3_c0` |
| `D> 1 1 1 1 1 1 0 0` | 11 | 1 of 7 cells wrong, 124 times | `step_D_b_3k3_c0` |
| `D> 1 1 1 1 1 1 1 1 1 0 0` | 16 | 1 of 10 cells wrong, 121 times | `step_D_b_3k3_c0` |
| `D> 1 1 1 1 1 1 1 1 1 1 1 1 0 0` | 21 | 1 of 13 cells wrong, 119 times | `step_D_b_3k3_c0` |
| `D> 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 0` | 26 | 1 of 16 cells wrong, 116 times | `step_D_b_3k3_c0` |
| `D> 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 0` | 31 | 1 of 19 cells wrong, 115 times | `step_D_b_3k3_c0` |

24 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- Against our open condition "Small reductions to a two- or three-number orbit": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 9495](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L9495): proved to halt together with `1LB0LB_1RB0RC_1LD1RC_1LE0LA_1LF1LA_---0RA`

## Wiki and community tracker

- Tracker class: Quadratic Mess, listed as a cryptid.
- Tracker note: Part of Category 1
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 218,103,807 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^9,603 steps (trusted).
- DeepMind states a deeper reach (10^38,315).
- We have our own proved map: `lean/Map.lean` (state (p, r), halts when p = 2 and 3 ∣ r).
