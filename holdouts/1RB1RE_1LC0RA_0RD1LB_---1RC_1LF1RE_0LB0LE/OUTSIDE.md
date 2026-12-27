# What others know about 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RE_1LC0RA_0RD1LB_HHH1RC_1LF1RE_0LB0LE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RE_1LC0RA_0RD1LB_HHH1RC_1LF1RE_0LB0LE.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Space Needle. Their stated simulation reach: 10^29,511 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout
> `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE`
> (see <https://wiki.bbchallenge.org/wiki/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE>)
> (**BMO1**, `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE`, `suspect_19`).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$A(a, b, c) := 0^\infty\,(10)^a\,0\,\mathrm{A}{>}\,(01)^b\,1^c\,0^\infty$$
> at $A(0, 0, 2)$ in 8 steps, and every $A(a, b, c)$ advances in `ReachesPlus` either to another
> $A(a', b', c')$ or to a halting configuration (when $a = 0$ and $c = 1$).
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> A(a, b, c) = 0^inf (10)^a 0 A> (01)^b 1^c 0^inf
>
> A(a, b, 0)     -> A(a, 0, 2b+2)
> A(0, b, 1)     -> Halt
> A(0, b, d+2)   -> A(b+2, 0, d+1)
> A(a+1, b, d+1) -> A(a, b+2, d)
>
> Start: A(0, 0, 2), reached after 8 raw TM steps
> ```
>
> Iterating the fourth rule reduces the system to the 2-parameter slice $S(a, c) := A(a, 0, c)$:
>
> ```text
> Consider:
> S(a, c) = 0^inf (10)^a 0 A> 1^c 0^inf
>
> S(a+c, c)     -> S(a, 4c+2)
> S(a, a+1)     -> Halt
> S(a, a+d+2)   -> S(2a+2, d+1)
>
> Start: S(0, 2), reached after 8 raw TM steps
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_A 0 0 2)
shift_AB
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight A l (append ([01] ^ k) r)) (Cfg.headRight A (append ([01] ^ k) l) r)
shift_CB
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C (append ([01] ^ k) l) (append [1] r)) (Cfg.headRight C l (append ([1] ^ (2 * k)) (append [1] r)))
shift_E_right
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight E l (append ([1] ^ k) r)) (Cfg.headRight E (append ([1] ^ k) l) r)
shift_FE_1
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight F (append ([1] ^ k) l) (append [1] r)) (Cfg.headRight F l (append ([1] ^ k) (append [1] r)))
shift_FE_10
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight F (append ([01] ^ k) l) (append [11] r)) (Cfg.headRight F l (append [11] (append ([01] ^ k) r)))
shift_CD
    (k : ℕ) (l r : tape) : ReachesStar target (Cfg.headRight C l (append ([01] ^ k) r)) (Cfg.headRight C (append ([10] ^ k) l) r)
bounce_CB_00
    (a : ℕ) (r : tape) : ReachesPlus target (Cfg.headRight C (append [0] (append ([01] ^ a) default)) (append [1] r)) (Cfg.headRight A (append [0] (append ([01] ^ a) default)) (append [1] r))
step_A_c0
    (a b : ℕ) : ReachesPlus target (cfg_A a b 0) (cfg_A a 0 (2 * b + 2))
step_A_a0_c1
    (b : ℕ) : ∃ cfg', ReachesPlus target (cfg_A 0 b 1) cfg' ∧ (step target cfg').isNone
step_A_a0_c_ge2
    (b d : ℕ) : ReachesPlus target (cfg_A 0 b (d + 2)) (cfg_A (b + 2) 0 (d + 1))
step_A_asucc_csucc
    (a' b d : ℕ) : ReachesPlus target (cfg_A (a' + 1) b (d + 1)) (cfg_A a' (b + 2) d)
step_A
    (a b c : ℕ) : ∃ cfg', ReachesPlus target (cfg_A a b c) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 0 0 A> 1 0 0 0` | 13 | 1 of 7 cells wrong, 2 times | `step_A_a0_c1` |
| `0 0 0 0 A> 0 1 1 0 0 0` | 19 | 2 of 9 cells wrong, 14 times | `step_A_a0_c1` |
| `0 0 0 0 A> 0 1 0 1 1 0 0 0` | 25 | 2 of 11 cells wrong, 14 times | `step_A_a0_c1` |
| `0 0 0 0 A> 0 1 0 1 0 1 1 0 0 0` | 31 | 2 of 13 cells wrong, 14 times | `step_A_a0_c1` |
| `0 0 0 0 A> 0 1 0 1 0 1 0 1 1 0 0 0` | 37 | 2 of 15 cells wrong, 15 times | `step_A_a0_c1` |
| `0 0 0 0 A> 0 1 0 1 0 1 0 1 0 1 1 0 0 0` | 43 | 1 of 17 cells wrong, once; always the cell 2 to the left | `step_A_a0_c1` |
| `0 0 0 0 A> 0 1 0 1 0 1 0 1 0 1 0 1 1 0 0 0` | 49 | 1 of 19 cells wrong, once; always the cell 3 to the left | `step_A_a0_c1` |
| `0 0 0 0 A> 0 1 0 1 0 1 0 1 0 1 0 1 0 1 1 0 0 0` | 55 | 1 of 21 cells wrong, once; always the cell 2 to the left | `step_A_a0_c1` |

22 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "Small reductions to a two- or three-number orbit": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [rwst/bbchallenge: 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE) (6 files name this machine)
- [rwst/bbchallenge: 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/previous-work](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE/previous-work)
- [rwst/bbchallenge: BusyLean](https://github.com/rwst/bbchallenge/tree/a9581b9/BusyLean) (2 files name this machine)
- [rwst/bbchallenge: lakefile.toml](https://github.com/rwst/bbchallenge/tree/a9581b9/lakefile.toml)

## Wiki and community tracker

- Wiki: **BMO1**, potential Cryptid, chaotic: a piecewise affine map on (a, b); Beaver Math Olympiad problem 1 (June 2024).
- Wiki pages that name it (export of 17 November 2026): [1RB1RE 1LC0RA 0RD1LB ---1RC 1LF1RE 0LB0LE](https://wiki.bbchallenge.org/wiki/1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE), [1RB0RD 0LC1RA 0RA1LB 1RE1LB 1LF1LB ---1LE](https://wiki.bbchallenge.org/wiki/1RB0RD_0LC1RA_0RA1LB_1RE1LB_1LF1LB_---1LE), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [BMO 1](https://wiki.bbchallenge.org/wiki/BMO_1), [Beaver Math Olympiad](https://wiki.bbchallenge.org/wiki/Beaver_Math_Olympiad), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids).
- Tracker class: Quadratic Mess, listed as a cryptid.
- Tracker note: BMO 1. Potential cryptid
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 243,269,631 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^20,372 steps (trusted).
- DeepMind states a deeper reach (10^29,511).
- We have our own proved map: `lean/Map.lean` (state (p, r), halts when r = p + 1).
