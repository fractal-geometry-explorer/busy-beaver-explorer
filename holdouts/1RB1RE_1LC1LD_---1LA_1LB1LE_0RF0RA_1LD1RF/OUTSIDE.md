# What others know about 1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- **Outside proof or run:** halts, by Yeyito (github.com/Yeyito777), work done by AI agents (Claude), not yet reviewed by a person: https://github.com/Yeyito777/bbchallenge-discoveries/tree/main/bb6-hydra-point

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RE_1LC1LD_HHH1LA_1LB1LE_0RF0RA_1LD1RF.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RE_1LC1LD_HHH1LA_1LB1LE_0RF0RA_1LD1RF.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Tetrational Hydra-Reset (Racheline / ShiftOv6). Their stated simulation reach: 10^83,659 steps (7 December snapshot, method not stated).

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsValidAcceleration` proofs for the
> 6-state, 2-symbol Busy Beaver holdout `1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF`
> (<https://wiki.bbchallenge.org/wiki/1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF>,
> **HydraShift6**, `cryptid_12`, `1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF`, `suspect_85`).
>
> Starting from the blank tape (`init []`), the trajectory reaches the canonical configuration family
> $$A(m, n) := 0^\infty\,1^{m+1}\,(01)^n\,0\,\mathrm{A}{>}\,0^\infty$$
> at $A(0, 1)$ in 15 steps, and every $A(m, n)$ advances in `ReachesPlus` either to another
> $A(m', n')$ or to a halting configuration.
>
> ## Collatz-like Acceleration Rules
>
> ```text
> Consider:
> A(m, n) = 0^inf 1^(m+1) (01)^n 0 A> 0^inf
>
> A(0, 2i)       -> Halt
> A(0, 2i+1)     -> A(6i+6, 1)
> A(1, 2i)       -> Halt
> A(1, 2i+1)     -> Halt
> A(2, 2i)       -> A(6i+5, 1)
> A(2, 2i+1)     -> A(6i+9, 1)
> A(3, 2i)       -> A(0, 3i+3)
> A(3, 2i+1)     -> A(0, 3i+5)
> A(m+4, 2i)     -> A(m, 3i+4)
> A(m+4, 2i+1)   -> A(m, 3i+6)
>
> Start: A(0, 1), reached after 15 raw TM steps
> ```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `0 0 0 1 D> 0` | 4 | 1 of 4 cells wrong, 74,942,410 times | `close_D_m1_halt` |
| `0 0 1 0 A> 0 0 0 0` | 18 | 1 of 7 cells wrong, 30 times | `step_A_m0_even` |
| `0 0 0 1 1 0 A> 0 0 0 0` | 20 | 2 of 9 cells wrong, 2 times | `step_A_m1_even` |
| `0 0 1 0 1 0 1 0 A> 0 0 0 0 0 0` | 46 | 1 of 13 cells wrong, 26 times | `step_A_m0_even` |
| `0 0 0 1 1 0 1 0 A> 0 0 0 0 0 0` | 42 | 1 of 13 cells wrong, once; always the cell 5 to the left | `step_A_m1_odd` |
| `0 0 0 1 1 0 1 0 1 0 A> 0 0 0 0 0 0` | 48 | 2 of 15 cells wrong, once | `step_A_m1_even` |
| `0 0 1 0 1 0 1 0 1 0 1 0 A> 0 0 0 0 0 0 0 0` | 86 | 1 of 19 cells wrong, 25 times; always the cell 12 to the left | `step_A_m0_even` |
| `0 0 0 1 1 0 1 0 1 0 1 0 A> 0 0 0 0 0 0 0 0` | 82 | 3 of 19 cells wrong, 27 times | `step_A_m1_odd` |

83 longer shapes from the same statements are left out.

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Other repositories

- [Yeyito777/bbchallenge-discoveries: README.md](https://github.com/Yeyito777/bbchallenge-discoveries/tree/36e60d3/README.md)
- [Yeyito777/bbchallenge-discoveries: bb6-hydra-point](https://github.com/Yeyito777/bbchallenge-discoveries/tree/36e60d3/bb6-hydra-point) (3 files name this machine)
- [Yeyito777/bbchallenge-discoveries: bb6-hydra-point/research](https://github.com/Yeyito777/bbchallenge-discoveries/tree/36e60d3/bb6-hydra-point/research) (9 files name this machine)
- [rwst/bbchallenge: 1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF) (5 files name this machine)
- [rwst/bbchallenge: 1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF/previous-work](https://github.com/rwst/bbchallenge/tree/a9581b9/1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF/previous-work)
- [thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---: scan/m65](https://github.com/thomasreus-bb/bb6-vampire-family-1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---/tree/17a0bf5/scan/m65)

## Wiki and community tracker

- Wiki: **probviously halting**, Cryptid (Racheline, July 2024).
- Wiki pages that name it (export of 17 November 2026): [1RB1RE 1LC1LD ---1LA 1LB1LE 0RF0RA 1LD1RF](https://wiki.bbchallenge.org/wiki/1RB1RE_1LC1LD_---1LA_1LB1LE_0RF0RA_1LD1RF), [BB(6)](https://wiki.bbchallenge.org/wiki/BB(6)), [Cryptids](https://wiki.bbchallenge.org/wiki/Cryptids).
- Tracker class: Bell-like, listed as a cryptid.
- Tracker note: Probviously halting tetrational cryptid
- Newer tracker: Its halting reduces to a Collatz-like question.
