# What others know about 1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_HHH1RE.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_HHH1RE.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Tetrational Hydra-Reset (Racheline / ShiftOv6). Their stated simulation reach: 10^184,638 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE`
> (`cryptid_17`, `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE`, `suspect_54`; see
> <https://wiki.bbchallenge.org/wiki/1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE>).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$A(a, b, c) := 0^\infty\,1^a\,0\,(10)^b\,0\,(11)^{c+1}\,\mathrm{B}{>}\,0^\infty$$
> at $A(3, 0, 0)$ in 17 steps, and every $A(a, b, c)$ advances in `ReachesPlus` either to another
> $A(a', b', c')$ or to a halting configuration (when $a = 0$ and $b = 0$).
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> A(a, b, c) = 0^inf 1^a 0 (10)^b 0 (11)^{c+1} B> 0^inf
>
> A(a, b+2, c) -> A(a, b, c+3)
> A(a+1, 0, c) -> A(a, c, 2)
> A(a+1, 1, c) -> A(a, c, 6)
> A(0, 1, c)   -> A(2c+9, 0, 0)
> A(0, 0, c)   -> Halt
>
> Start: A(3, 0, 0), reached after 17 raw TM steps
> ```

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_reaches_start
    ReachesStar target (init []) (cfg_A 3 0 0)
shift_A_left_11
    (l r : tape) (n : ℕ) : ReachesStar target (Cfg.headLeft A (append ([11] ^ n) l) r) (Cfg.headLeft A l (append ([10] ^ n) r))
shift_B_right_10
    (l r : tape) (n : ℕ) : ReachesStar target (Cfg.headRight B l (append ([10] ^ n) r)) (Cfg.headRight B (append ([11] ^ n) l) r)
shift_F_right_10
    (l r : tape) (n : ℕ) : ReachesStar target (Cfg.headRight F l (append ([10] ^ n) r)) (Cfg.headRight F (append ([11] ^ n) l) r)
shift_C_right_10
    (l r : tape) (n : ℕ) : ReachesStar target (Cfg.headRight C l (append ([10] ^ n) r)) (Cfg.headRight C (append ([10] ^ n) l) r)
step_A_b_ge2
    (a b c : ℕ) : ReachesPlus target (cfg_A a (b + 2) c) (cfg_A a b (c + 3))
step_A_b0_asucc
    (a c : ℕ) : ReachesPlus target (cfg_A (a + 1) 0 c) (cfg_A a c 2)
step_A_b1_asucc
    (a c : ℕ) : ReachesPlus target (cfg_A (a + 1) 1 c) (cfg_A a c 6)
step_A_b1_a0
    (c : ℕ) : ReachesPlus target (cfg_A 0 1 c) (cfg_A (2 * c + 9) 0 0)
step_A_b0_a0
    (c : ℕ) : ∃ cfg', ReachesPlus target (cfg_A 0 0 c) cfg' ∧ (step target cfg').isNone
step_A_all
    (a b c : ℕ) : ∃ cfg', ReachesPlus target (cfg_A a b c) cfg' ∧ (IsInPatternSet ps cfg' ∨ (step target cfg').isNone)
step_A_b1_asucc_aux
    (a c : ℕ) : ReachesPlus target (cfg_A (a + 1) 1 c) (cfg_A a (c + 4) 0)
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 0 1 1 B> 0 0 0` | 22 | 1 of 7 cells wrong, 11 times | `step_A_b0_a0` |
| `0 0 0 1 1 1 1 B> 0 0 0` | 30 | 2 of 9 cells wrong, 23 times | `step_A_b0_a0` |
| `0 0 0 1 1 1 1 1 1 B> 0 0 0` | 38 | 1 of 11 cells wrong, 15 times | `step_A_b0_a0` |
| `0 0 0 1 1 1 1 1 1 1 1 B> 0 0 0` | 46 | 1 of 13 cells wrong, 8 times; always the cell 10 to the left | `step_A_b0_a0` |
| `0 0 0 1 1 1 1 1 1 1 1 1 1 B> 0 0 0` | 54 | 2 of 15 cells wrong, 22 times | `step_A_b0_a0` |
| `0 0 0 1 1 1 1 1 1 1 1 1 1 1 1 B> 0 0 0` | 62 | 1 of 17 cells wrong, 13 times | `step_A_b0_a0` |
| `0 0 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 B> 0 0 0` | 70 | 1 of 19 cells wrong, 8 times; always the cell 16 to the left | `step_A_b0_a0` |
| `0 0 0 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 B> 0 0 0` | 78 | 2 of 21 cells wrong, 19 times | `step_A_b0_a0` |

22 longer shapes from the same statements are left out.

- Not shown to be complete: there may be other ways to halt.
- Against our open condition "Small reductions to a two- or three-number orbit": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.
- This machine can only halt on untouched tape at the right end (`holdouts/HALT_SIDE.md`), so a shape matters only when it stands at that end. Every shape listed can stand there, so none is ruled out.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [int-y1/proofs: BusyLean/BusyLean.lean](https://github.com/int-y1/proofs/tree/a730c63/BusyLean/BusyLean.lean)
- [int-y1/proofs: BusyLean/Individual/1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE.lean](https://github.com/int-y1/proofs/tree/a730c63/BusyLean/Individual/1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE.lean)
- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m62](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m62)

## Wiki and community tracker

- Wiki: **probviously halting**, Cryptid: a 3-tuple (a, b, c) falls to (0, 0, c) or (0, 1, c) with equal chance, and (0, 0, c) halts (mxdys, July 2025).
- Wiki pages that name it (export of 17 November 2026): [1RB0LD 1RC1RA 1LD0RB 1LE1LA 1RF0RC ---1RE](https://wiki.bbchallenge.org/wiki/1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids).
- Tracker class: Bell-like, listed as a cryptid.
- Tracker note: Probviously halting cryptid
- Newer tracker: Its halting reduces to a Collatz-like question.

## Used here

- DeepMind's map ran here for 276,824,063 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^(9·10^39,989) steps (native).
- We have our own proved map: `lean/Macro.lean` (state (a, K, j), halts when a = 0 and K even).
