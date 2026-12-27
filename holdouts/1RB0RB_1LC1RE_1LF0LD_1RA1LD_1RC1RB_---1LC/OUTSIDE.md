# What others know about 1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_HHH1LC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_HHH1LC.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Space Needle. Their stated simulation reach: 10^4,594 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC`
> (`cryptid_20`, `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC`, `suspect_93`, belonging to the **Space Needle** family; see
> <https://wiki.bbchallenge.org/wiki/1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC>).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$P(a, b, c) := 0^\infty\,1^a\,\mathrm{D}{>}\,0\,1^b\,0\,1^c\,0^\infty$$
> at $P(0, 0, 1)$ in 3 steps, and every $P(a, b, c)$ advances in `ReachesPlus` either to another
> $P(a', b', c')$ or to a halting configuration (when $a = 0$ and $b = 1$).
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> P(a, b, c) = 0^inf 1^a D> 0 1^b 0 1^c 0^inf
>
> P(a, 0, 2k)      -> P(0, a+2k+1, 1)
> P(a, 0, 2k+1)    -> P(0, a+2k+2, 2)
> P(0, 1, c)       -> Halt
> P(a+1, 1, c)     -> P(0, a, c+3)
> P(a, 2k+2, 0)    -> P(a+1, 2k, 2)
> P(a, 2k+2, c+1)  -> P(a+1, 2k+2, c)
> P(a, 2k+3, c)    -> P(a+1, 2k+1, c+1)
>
> Start: P(0, 0, 1), reached after 3 raw TM steps
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_P 0 0 1)
shift_D_1
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight D (append ([1] ^ k) l) (append [1] r)) (Cfg.headRight D l (append [1] (append ([1] ^ k) r)))
shift_B_11
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight B l (append ([11] ^ k) r)) (Cfg.headRight B (append ([11] ^ k) l) r)
shift_B_even
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight B l (append ([1] ^ (2 * k)) r)) (Cfg.headRight B (append ([1] ^ (2 * k)) l) r)
sweep_left_D
    (k : ℕ) (l r : tape) : ReachesPlus target (Cfg.headRight D (append ([1] ^ k) (append [0] l)) (append [1] r)) (Cfg.headRight D l (append [0] (append ([1] ^ (k + 1)) r)))
sweep_left_D_default
    (k : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight D (append ([1] ^ k) default) (append [1] r)) (Cfg.headRight D default (append [0] (append ([1] ^ (k + 1)) r)))
step_P_b0_even
    (a k : ℕ) : ReachesPlus target (cfg_P a 0 (2 * k)) (cfg_P 0 (a + 2 * k + 1) 1)
step_P_b0_odd
    (a k : ℕ) : ReachesPlus target (cfg_P a 0 (2 * k + 1)) (cfg_P 0 (a + 2 * k + 2) 2)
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
step_P
    (a b c : ℕ) : ∃ cfg', ReachesPlus target (cfg_P a b c) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 D> 0 1 0` | 6 | 1 of 4 cells wrong, 38 times; always the cell 2 to the right | `step_P_b1_a0` |

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "Small reductions to a two- or three-number orbit": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the left end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC.v, line 9](https://github.com/ccz181078/busycoq/blob/2e09779/verify/1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC.v#L9): `Init:  c0 -->* P 2`

## Other repositories

- [rwst/bbchallenge: 1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC)
- [rwst/bbchallenge: BusyLean](https://github.com/rwst/bbchallenge/tree/a9581b9/BusyLean)
- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/bmapAB.py](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/bmapAB.py)

## Wiki and community tracker

- Wiki: **Space Needle-like**, Cryptid, probviously non-halting (mxdys, August 2024).
- Wiki pages that name it (export of 17 November 2026): [1RB0RB 1LC1RE 1LF0LD 1RA1LD 1RC1RB ---1LC](https://wiki.bbchallenge.org/wiki/1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids).
- Tracker class: Quadratic Mess, listed as a cryptid.
- Tracker note: Cryptid, Part of Category 1
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 260,046,847 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^23,003 steps (trusted).
- We have our own proved map: `lean/Map.lean` (state (p, r), halts when p = 1).
