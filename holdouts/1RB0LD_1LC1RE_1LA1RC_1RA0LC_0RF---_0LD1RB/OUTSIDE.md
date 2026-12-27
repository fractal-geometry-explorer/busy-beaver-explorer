# What others know about 1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## Decisions and proofs

- busycoq pull request 160: halts (`verify/M_1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RFHHH_0LD1RB.v`).

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RFHHH_0LD1RB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RFHHH_0LD1RB.lean) (main at `b4d84c3`): reduction to a pair of stacks of numbers.
- Their family name: Unary-Binary Bounded Stack Counter. Their stated simulation reach: 10^184.8 steps (7 December snapshot, method not stated).

### Their description

> Formal `HasStackReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB`.
>
> Mixed-separator `(1, 2)` bounded-stack counter sweep closed under 2-step contractions
> (`a_zero_sep1_two_steps`, `e_one_sep0_two_steps`).

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `A> 0 1 1` | 2 | 1 of 2 cells wrong, 12,507,588 times; always the cell 2 to the right | `validStack760_halt_A_pos_head` |
| `0 1 C> 0 1` | 5 | 1 of 3 cells wrong, 18,747,198 times | `validStack760_halt_C_zero_singleton_zero_cons` |
| `E> 0 1 1 1` | 3 | 1 of 3 cells wrong, 18,738,247 times | `validStack760_halt_E_ge2_head` |
| `E> 0 1 1 0 0 1 1` | 8 | 1 of 6 cells wrong, 6,652 times; always the cell 6 to the right | `validStack760_halt_E_one_sep1_to_A` |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- It is on neither of our two lists of near misses, so there was no stated condition to compare with.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 3429](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L3429): proved to halt together with `1LB0RD_1LC1LE_1RA1LC_1LA0RC_0LF---_0RD1LB`

## Wiki and community tracker

- Tracker class: Skelet 1-like Class 1.
- Tracker: simulated to: 1.0e20 steps
