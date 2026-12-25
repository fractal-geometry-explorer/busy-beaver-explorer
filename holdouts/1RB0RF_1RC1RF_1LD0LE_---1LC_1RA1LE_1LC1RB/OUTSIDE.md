# What others know about 1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RF_1RC1RF_1LD0LE_HHH1LC_1RA1LE_1LC1RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0RF_1RC1RF_1LD0LE_HHH1LC_1RA1LE_1LC1RB.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Space Needle. Their stated simulation reach: 10^51,912 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB`
> (<https://wiki.bbchallenge.org/wiki/1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB>,
> Parity-Collatz holdout (`1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB`, `suspect_34`)).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$P(a, b, c) := 0^\infty\,1^a\,\mathrm{E}{>}\,0\,1^b\,0\,1^c\,0^\infty$$
> at $P(0, 0, 2)$ in 5 steps, and every $P(a, b, c)$ advances in `ReachesPlus` either to another
> $P(a', b', c')$ or to a halting configuration (when $a = 0$ and $b = 1$).
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> P(a, b, c) = 0^inf 1^a E> 0 1^b 0 1^c 0^inf
>
> P(a, 0, 2k)       -> P(0, a+2k+1, 2)
> P(a, 0, 2k+1)     -> P(0, a+2k+2, 1)
> P(0, 1, c)        -> Halt
> P(a+1, 1, c)      -> P(0, a, c+3)
> P(a, 2k+2, 0)     -> P(a+1, 2k, 2)
> P(a, 2k+2, c+1)   -> P(a+1, 2k+2, c)
> P(a, 2k+3, c)     -> P(a+1, 2k+1, c+1)
>
> Start: P(0, 0, 2), reached after 5 raw TM steps
> ```
>
> Iterating the even-$b$ countdown transitions yields the 6-rule system:
>
> ```text
> P(a, 0, 2k)     -> P(0, a+2k+1, 2)
> P(a, 0, 2k+1)   -> P(0, a+2k+2, 1)
> P(0, 1, c)      -> Halt
> P(a+1, 1, c)    -> P(0, a, c+3)
> P(a, 2k+2, c)   -> P(0, a+c+3k+4, 2)
> P(a, 2k+3, c)   -> P(a+1, 2k+1, c+1)
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_P 0 0 2)
shift_E_1
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight E (append ([1] ^ k) l) (append [1] r)) (Cfg.headRight E l (append [1] (append ([1] ^ k) r)))
shift_F_11
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight F l (append ([11] ^ k) r)) (Cfg.headRight F (append ([11] ^ k) l) r)
shift_B_11
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight B l (append ([11] ^ k) r)) (Cfg.headRight B (append ([11] ^ k) l) r)
shift_F_even
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight F l (append ([1] ^ (2 * k)) r)) (Cfg.headRight F (append ([1] ^ (2 * k)) l) r)
shift_B_even
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight B l (append ([1] ^ (2 * k)) r)) (Cfg.headRight B (append ([1] ^ (2 * k)) l) r)
sweep_left_E
    (k : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight E (append ([1] ^ k) (append [0] l)) (append [1] r)) (Cfg.headRight E l (append [0] (append ([1] ^ (k + 1)) r)))
sweep_left_E_default
    (k : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight E (append ([1] ^ k) default) (append [1] r)) (Cfg.headRight E default (append [0] (append ([1] ^ (k + 1)) r)))
step_P_b0_even
    (a k : ℕ) : ReachesPlus target (cfg_P a 0 (2 * k)) (cfg_P 0 (a + 2 * k + 1) 2)
step_P_b0_odd
    (a k : ℕ) : ReachesPlus target (cfg_P a 0 (2 * k + 1)) (cfg_P 0 (a + 2 * k + 2) 1)
step_P_b1_a0
    (c : ℕ) : ∃ cfg', ReachesPlus target (cfg_P 0 1 c) cfg' ∧ (step target cfg').isNone
step_P_b1_succ
    (a c : ℕ) : ReachesPlus target (cfg_P (a + 1) 1 c) (cfg_P 0 a (c + 3))
step_P_b_odd
    (a k c : ℕ) : ReachesPlus target (cfg_P a (2 * k + 3) c) (cfg_P (a + 1) (2 * k + 1) (c + 1))
step_P_b_even_succ
    (a k c : ℕ) : ReachesPlus target (cfg_P a (2 * k + 2) (c + 1)) (cfg_P (a + 1) (2 * k + 2) c)
step_P_b_even_zero
    (a k : ℕ) : ReachesPlus target (cfg_P a (2 * k + 2) 0) (cfg_P (a + 1) (2 * k) 2)
drain_c
    (c a k : ℕ) : ReachesStar target (cfg_P a (2 * k + 2) c) (cfg_P (a + c) (2 * k + 2) 0)
step_b_even2
    (a k : ℕ) : ReachesPlus target (cfg_P a (2 * k + 4) 0) (cfg_P (a + 3) (2 * k + 2) 0)
drain_b_even
    (k a : ℕ) : ReachesPlus target (cfg_P a (2 * k + 2) 0) (cfg_P (a + 3 * k + 1) 0 2)
accel_P_even
    (a k c : ℕ) : ReachesPlus target (cfg_P a (2 * k + 2) c) (cfg_P 0 (a + c + 3 * k + 4) 2)
step_P
    (a b c : ℕ) : ∃ cfg', ReachesPlus target (cfg_P a b c) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 E> 0 1 0` | 6 | 1 of 4 cells wrong, 39 times | `step_P_b1_a0` |

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "n + 2 a power of two": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/bmapAB.py](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/bmapAB.py)
- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m13](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m13)

## Wiki and community tracker

- Wiki: **Space Needle-like**, Cryptid, probviously non-halting.
- Wiki pages that name it (export of 17 November 2026): [1RB0RF 1RC1RF 1LD0LE ---1LC 1RA1LE 1LC1RB](https://wiki.bbchallenge.org/wiki/1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)).
- Tracker class: Quadratic Mess, listed as a cryptid.
- Tracker note: Part of Category 1
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 310,378,495 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^86,030 steps (trusted).
- We have our own proved map: `lean/Macro.lean` (state n, halts when n+2 is a power of 2 (≥ 4)).
