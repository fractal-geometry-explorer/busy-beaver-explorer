# A stack counter, and a halt only after an overflow (25 December 2026)

Kept in its own file so that it does not touch the README and status.json, which another piece of work on this machine
is changing at the same time. Fold it into the README when both have landed.

With its states renamed (E, F, B, C, A, D to A, B, C, D, E, F) this machine is `1RB0LD_0RC---_1LD0RF_0LE0RC_1RC1LF_0LA1LB`.
The odometer tokens of [`1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB`](../1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/README.md) (L0 = `0010`, L1 = `1010`, L2 = `110` right of the head, a stream
of bits left of it) work here too. The rules on the stack (state B here) are the same as there; only the rules on the
stream (state E here) differ:

| stream | rule | steps |
|---|---|---|
| `0` | a call on the stack, the 0 becomes 1 | 6 |
| `100` | push L2 | 13 |
| `110` | becomes `000` | 12 |
| `1010` | push L0 | 4 |
| `1110` | push L1 | 6 |
| `10110` | push L1, a 0 stays | 16 |
| `11110` | becomes `00100` | 16 |
| `10111`, `11111` | halt | 4, 6 |

`python3 py/tokens.py --lean` finds these rules with the other machine's rule finder and writes `lean/Tokens.lean` (each
rule proved by evaluation for every stack and stream, kernel; also the 11 steps from blank tape to the first reading
position). So the stack is the same counter: a call turns L0 into L1; it turns L1 into L0 and passes one call down; L2
passes three calls down; on the empty stack the call overflows.

**In Lean.** `lean/Overflow.lean` is the other machine's `lean/Overflow.lean` carried over to these stream rules. The
stack's room `cap` (L0 `2c+1`, L1 `2c`, L2 `c/3`) is all that matters between overflows (`call`), and

    halts_iff : HaltsFromBlank ↔ ∃ n X, steps n init = some (Cl [] X) ∧ Dies 0 (cons true (cons false X))

(kernel; axioms propext, Classical.choice, Quot.sound). The machine halts from blank tape exactly when, at some overflow
(state B on the empty stack, stream `X`), the number-and-stream system `Dies` started with no room on `10X` meets a
halting word before a call finds no room. Both files are in `lean/check.sh`.

**Run from overflow to overflow.** `py/overflow.py` does the calls that stay above the bottom by arithmetic, with exact
step counts. `python3 py/overflow.py check` compares it with the rule-by-rule run on the first 20 overflows and checks
on the machine that they are overflows (state B on a 1, blank tape to the right). A direct run confirms overflows 23 to
26 too (steps 92,834,315, 226,897,531, 435,247,331 and 1,645,555,861). `py/overflow_240.txt` (3 minutes): no halt in the
first 240 overflows, about 10^133.7 steps. This is a check independent of `py/digit_jump.py` (10^283 steps), built on
different rules.

**The link with the other machine.** At each of the first 240 overflows the stream has exactly the same length in both
machines (1, 8, 15, 22, 29, 31, ..., 2,757 bits; compare the two `py/overflow_240.txt`). The streams are equal up to
overflow 11 and differ in the middle after that. An overflow here is a move of the left end, so this is the
same-turns relation at the level of the counter. Each machine's open question is now a statement about its own
overflow streams: that `Dies 0 (10X)` fails for each of them.
