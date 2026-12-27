# 1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---

bbchallenge id 11545. One of the six-state holdouts whose halting from blank tape is open. Family: **mixed-radix counter: base-3 digits `101`, base-2 digits `1010` / `1000`; digit rule and exchange rule proved in Lean**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LD |
| B | 1LC | 0RD |
| C | 0LA | 0RB |
| D | 0LE | 1LF |
| E | 1RF | 0LC |
| F | 0RB | --- |

## What it does

**Extensions of the left end.** Each time the head reaches a new cell at the left end it is in state C and the tape reads
`C>0 0^2 1 0 (1^2 0)^m V`, with V a word of the tokens `1 0`, `1^2 0` and `0^3 1`; two more cells follow within 12
steps. m goes up and down (it fell 14 times in 10^11 steps), and V changes along its whole length between extensions.
The last seven extensions came at 1.5, 3.2, 8.1, 23, 36, 43 and 65 billion steps (ratios 1.2 to 2.8), so this is not
a binary counter. The machine halts only in state F reading a 1.

**A counter in two bases.** Cut the tape into words `1^a 0^b`; only `10`, `110`, `1000` and `11000` occur. Between
two extensions (steps 230,340,555 to 249,136,554) count how often the head crosses the left edge of each word going
right (`py/visits.py`, output `py/visits_2.3e8.txt`):

    left end   0, 2, 12, 44, 142, 430, 1294, 3645, 10935, 32805, 98415      ×3 per 110 word
               29524, 14762, 7381                                            ×1/2 per binary word pair
               ×5/2, then 18455, 55365, 166095, 498285                       ×3 per 110 word (the busiest point)
               149485, 74743, ... ×5/2, ×3/10, ×3/5 at junctions, ... 2, 1   ×1/2 per binary pair, to the right end

A base-b digit is passed b times as rarely as its neighbour on the busy side, so this is the visit profile of a
counter whose digits are the words: base 3 for `110`, base 2 for the pairs of `10` / `1000`, counting outwards from a
busiest point in the middle of the tape. The turn counts confirm the left block: from step 3,083,613 to 3,258,424 the
head turns at cells 5, 8, …, 20 from the left end 25, 75, 225, 675, 2025, 6075 times. The left end grows when the
base-3 block next to it overflows. The junction factors 5/2, 3/10 and 3/5 come from cutting the tape inside a digit; see
the next section.

## The digit rule and the exchange rule (25 December 2026)

**Digits.** Right of the head read `1010` = `0` and `1000` = `1` (base 2, 4 cells) and `101` = `T` (base 3, 3 cells). The
head arrives in state B and comes back in state D. `lean/Digits.lean` proves, for every word W followed by a 1:

    need(empty) = 1    need(0 W) = 2 need(W) - 1    need(1 W) = 2 need(W)    need(T W) = ceil(need(W) / 3)

- while need(W) >= 2 a visit comes back and lowers need by exactly 1 (`arrive`, `need_dec`);
- at need(W) = 1 the head gets through (`through`). It leaves each T in state 1, 2 or 3 (cells `010`, `011`, `001`): the
  number of times the T has sent the head on in its current round.

Over whole digits the crossing counts change by 3 or 1/2. The words `1^a 0^b` of `py/visits.py` cut inside digits, which gives
5/2 · 3/10 = 3/4 and 5/2 · 3/5 = 3/2.

**Exchange.** When the head gets through to the blank tape at the right end, the tape gains 2 cells and the head comes back
with a defect h = `01` on its left (`h_born`). h passes b (`h_b`) and T in state 1 (`h_T1`). Otherwise, with z = one cell `0`:

| meeting | becomes | cells | Lean |
|---|---|---|---|
| `T h`, T in state 2 or 3 | `z b` | 5 | `h_T2`, `h_T3` |
| `b z` | `h T` | 5 | `z_b` |
| `T z`, T in state 1 or 2 | `b` | 4 | `z_T1`, `z_T2`, `z_T2'` |
| `T z`, T in state 3 | `z T` | 4 | `z_T3` |

So `T T h` can become `b b` (`TTh`). Each move of the left end adds three cells, one new T (observed in the run).

**A halt.** `T z` in state 2 leaves the cells `0111` next to the head for one visit. If that visit brings back a new h, the
machine halts (`h_halt`). For that the word to the right must have need 1. In 10^1,271 steps `0111` was made 659 times, and
after step 10^9 the need was never below t^0.6 (t = step count). The other halting doors of the stack reduction (outer
modes) were not approached: mode DL was never entered up to 10^1,271 steps. No invariant is known; for arbitrary digit words this halt is not excluded.

**The machine with the same turns.** `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB` has the same digit rule, exchange moves and
halt, proved from its own table in its `lean/Digits.lean`. One move differs: from `0111` this machine goes back left and leaves
`1010`; the other sends its head right once more and leaves a passed base-2 digit. `py/twin_rules.py` tests the same on small
tapes. The moves at the left end are not compared in Lean.

**The turn law (measured, 25 December 2026).** With b base-2 and T base-3 digits on the tape, let W = (1201/2240) · 2^b / 3^T. The
tape next grows on the right if W < W*, on the left if W > W*, with 0.6177732 < W* < 0.6178002. A left move adds one T (W / 3); a
right move turns two T into two base-2 digits (W · 36). `twin_turns.py` checks this at 3,168 right turns (all after turn 40),
and both machines agree at 6,376 turns. The constant was read off the digits. Give the tape the value x at the blank right end = 1,
b0: 2x-1, b1: 2x, T: x/3, a passed b: 2x-1, a passed T in state k: (x+k-1)/3; then add 1/2. This value times 3^T/2^b does
not change at left moves, and in both machines it approaches 1201/2240, to 60 decimals at 680 base-2 digits.

**What is missing for a link.** The one different move changes the value by an amount that shrinks exponentially along the run, so the turns
can part only where 36^k/3^n comes extremely close to a fixed number. A proof needs a lower bound for that distance (of the kind
known for linear forms in logarithms) and a proof that the digits stay close to W. Agreeing turns alone would not show that the
machines halt together: a halt depends on the digits in the middle as well.

**How far the known halt is.** `lean/Digits.lean` proves need(W) >= 2^u / 3^T for every word W with u digits `1000` and T digits `101` (`need_lower`). So when `0111`
is made and 2^u > 3^T to its right, the visit comes back without a new defect and this halt does not happen (`safe`).
In the run of `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---` this held all 67 times `0111` was made up to 10^120 steps, and u - 1.585 T grew from 4 to 386.

The two sides are in balance only near the left end, so this halt needs a defect that has passed almost all T. Defects are absorbed
long before: after about 30 T on average and at most 51, on tapes of up to about 2,200 T (`py/defect_depth.py` in the folder of
`1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`, both machines). Beyond 30, each further T is passed with probability about 0.8, so with
over 4,000 T on the tape after 6,376 turns the chance is below 10^-300. Heuristic.

**Why this is not a proof.** Whether a defect passes a T depends on how often that T was visited modulo 3, that is, on digits of
numbers like 36^k / 3^n. A proof must exclude that these digits ever line up along the whole tape, which looks like the open questions
on the digits of powers of 2 in base 3. The halts outside this one (outer modes of the stack reduction) are not covered by this argument, but `halts_iff` (next section) puts every halt after a counter overflow.

**Jump simulator.** `py/digit_jump.py` does each clean stretch in one jump, step count included. Checked against the
plain machine at 1,656 configurations up to step 2,878,177 (`check`); an earlier version, equal to it over 20,000 outer moves, was
compared with the 42 rules at 3,079 configurations up to 3.3·10^9 steps, and gives the known left-end moves and the 27 near
misses up to 10^11 steps. No halt in 10^283 steps.

`c/digit_jump.cpp` is the same program in C++. After each of the first 400,000 outer moves, up to 10^101.9 steps, it agrees with
`py/digit_jump.py` in step count, mode and both stacks (`py/digit_compare.py`). In 28 minutes it made 64,128,000 outer moves:
no halt in 10^1,271 steps, 25,134 cells on the tape at the end.

## A stack counter, and a halt only after an overflow (25 December 2026)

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

**What this covers.** `halts_iff` is about every halt, the outer modes of the stack reduction included: any halting
run from blank tape passes an overflow after which `Dies` holds. So the halts that the section above leaves out (outer
modes) are not a separate case. They too need a halting word to line up after an overflow before the stack runs out of
room.

## Calls put off until the next overflow: no halt in 10^5000 steps (27 December 2026)

Between two overflows the stack only grows, and by `lean/Overflow.lean` all that matters of it is its room, one number. `lean/LazyCalls.lean` uses this. Its simulator `run` keeps
that number, and next to every digit it only notes how many calls were made while the digit was on top. The digits themselves are worked out at the next overflow, in one pass down the
stack (`fin`): a digit L0 or L1 hands on half of its calls, a digit L2 three times as many. A call then costs one subtraction and not a pass over the stack. The largest number of
calls that one digit got is a lower bound for the steps since the last overflow, and `run` adds these up.

Lean proves this right for every stack and stream (`fin_sound`, `run_sound`, `runs_of_run`; kernel only). From blank tape:

- no halt in the first 10^60 steps, by the kernel alone (`no_halt_1e60`, `lean/LazyRun.lean`, about 20 seconds);
- no halt in the first 10^5000 steps, by compiled code (`no_halt_1e5000`, `lean/LazyRunBig.lean`, `lean/check_lazy.sh`, about 4 minutes).

This is further than the longest run before it (10^1271 steps, `c/digit_jump.cpp`), which rests on an unproved program. The overflows and stream lengths agree with `py/overflow_240.txt` where compared (overflows 1 to 8 and 238 to 240).
The same file, with the other stream rules, does the same for [`1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB`](../1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/README.md). These are bounds only: they say nothing about later steps, and both machines stay open.

## Same turns as `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB`

Renaming this machine's states E, F, B, C, A, D to A, B, C, D, E, F gives `1RB0LD_0RC---_1LD0RF_0LE0RC_1RC1LF_0LA1LB`, which is `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB` except in D1 and E0. Every record turn from the third on has the same side and width as the other machine's, shifted by one cell
(58 of 58 shared turns; turns 53 to 60 were predicted from `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---` and then found in `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB`, the last at 2.87·10^12 steps). The tapes at the turns agree at both ends (the right 65 to 88
cells and the left 8 to 54) and differ in the middle, and the step counts are in ratio 0.82 to 3.5, so the
relation is not a cell-level simulation; on perturbed tapes the two sometimes halt differently. Details:
[REDUCED_EQUIVALENCE_SCREEN.md](../REDUCED_EQUIVALENCE_SCREEN.md), section on the F02/F03 pair. Heuristic.

Both machines are counters of the same Collatz-like kind: base-3 digits (`110` words) linked by sections of binary
words that pass carries on at the rate 3/2^k (measured: k = 2, 3, 4, 6), so the next carry depends on a residue that
changes with every pass. Same section, same rate, different middle words, which is why the turns agree but the
tapes do not. Measured with `py/visits.py` of `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---` (machine as third argument)
and `tools/py/eqvscreen/sections.py`; output `py/visits_2.3e8.txt`.

## What is established

**Proved in Lean, kernel only** (`lean/Blank.lean`): the halting configurations (`step_none_iff`); no halt in 10,000
steps (`blank_runs_kernel`).

The digit rule, the exchange rule and one way to halt (`lean/Digits.lean`), for every tape.

The simulator that puts calls off, and no halt in 10^60 steps (`lean/LazyCalls.lean`, `lean/LazyRun.lean`).
**Proved in Lean with `native_decide`**: no halt in 10^5000 steps (`no_halt_1e5000`).

**Computed** (trusted C): no halt in 10^11 steps (`tools/c/tmrun.c`; 262 cells, 203 left and 59 right of the start,
115 ones). All 61 left extensions have the shape above.

No halt in 10^1,271 steps with the jump simulator (`c/digit_jump.cpp`).

**Heuristic**: the width grows like the logarithm of the step count, at irregular times.

**Open**: an invariant that keeps a second defect from arriving too early, and the question.

The closed-tape-language search (`bbtools.ctl`, K up to 6, and K = 8 on the mirrored machine) finds no closed set, so
the halt is not confined to an edge.

## Status

Open. Kernel: halting configurations, no halt in 10^60 steps, digit and exchange rules; native: no halt in 10^5000 steps;
trusted: no halt in 10^11 steps (plain) and 10^1,271 steps (jump simulator).

## How far it was run

Direct simulation to 10^11 steps (`tools/c/tmrun.c`, earlier pass), and to 10^1,271 steps with
`c/digit_jump.cpp`. `bbtools.listframe` was tried as a first decider of structure: its case table of
head-turn frames keeps growing (115, 124, 137 cases after 10^5, 10^6, 4·10^6 steps), so the run is not a finite
frame map at that resolution.

## DeepMind's stack reduction

DeepMind's `M_1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RBHHH.lean` (google-deepmind/cryptids PR 57) proves
`HasStackReduction`: from step 51 the tape is a left stack of blocks `1^(a+1) 0` and a right stack of blocks
`1^(d+1) 0^(g+1)` (g = 0, 1, 2), sometimes with a list of tokens (`Z` = `0`, `D a` = `1^(a+1) 0`) between them, and
the run is a system of 42 rules in 7 modes (FB, CL, DB, DL, BR and the token modes BR·tok, DB·tok). The blocks used are
the words `10`, `110`, `1000`, `11000` above; the token loop is the base-2/base-3 carry. It does not decide halting.

- `pages/holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/stack-reduction.js` transcribes the rules (each with its Lean lemma and machine-step count).
  `py/check_stack_reduction.js check` compares the tape after each of the first 500,000 rules (2,916,510 steps) with
  a bare simulator, and checks that every left walk of the token loop lowers the Lean measure (zTotal, countW1,
  chargesU). Computed.
- `py/check_stack_reduction.js long 1e11` (output `py/stack_reduction_1e11.json`, about 15 minutes): no halting rule
  fires; mode DL is never entered; the outer modes are entered 3,831 times among 1.7·10^10 rule uses; left blocks stay
  ≤ 3 and tokens ≤ 2; the closest approach to a halt (tokens `D0, D1`, one 1 short) happens 27 times. Computed.
- Halting happens only through four rules (DL with top ≥ 1; DB·tok with `D0, D(a+2)` or `D(a+4)`; BR·tok at the right
  end with `D(a+2)`), reached through seven doors. A non-halting proof needs an invariant of the reached stacks that
  avoids them, as for the pair-stack relatives decided in busycoq PRs 103 and 115–119.
- Interactive explorer: `pages/holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/stack-reduction.html`.

## Open questions

* Bound from below the need of the word right of a defect, along the run. It is smallest near the left end, where the base-3
  digits are dense; the invariant has to say how they are spread.
* Prove the turn law, and that the two machines with the same turns halt together or not at all.

## Layout

| path | what it is |
|---|---|
| `lean/Tokens.lean`, `py/tokens.py` | the token rules on the stack and the stream (generated) |
| `lean/Overflow.lean` | the stack counter and `halts_iff`: a halt only after an overflow (by hand) |
| `py/overflow.py`, `py/overflow_240.txt` | overflow-to-overflow run with exact step counts, and its first 240 overflows |
| `lean/Machine.lean`, `lean/Blank.lean` | the machine, the halting configurations and bounded runs (generated) |
| `lean/Digits.lean` | the digit rule, the exchange rule and one way to halt |
| `py/digit_jump.py` | the jump simulator and its check |
| `c/digit_jump.cpp`, `py/digit_compare.py` | the same in C++ for long runs, and the comparison of the two |
| `py/twin_turns.py` | jump simulator on plain tapes for both machines; compares their turns and checks the turn law |
| `py/twin_rules.py` | the same rules tested on the machine with the same turns |
| `py/visits.py`, `py/visits_2.3e8.txt` | crossings of every word between two steps, and their ratios |
| `py/check_stack_reduction.js`, `py/stack_reduction_1e11.json` | checks of the transcribed stack reduction, and its counts to 10^11 steps |

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/lean/check.sh
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB--- 100000000000 records 100000
python3 holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/py/visits.py 230340600 249136500
node holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/py/check_stack_reduction.js check 500000
python3 holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/py/digit_jump.py check
python3 holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/py/digit_jump.py run 60
g++ -O2 -o digit_jump holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/c/digit_jump.cpp -lgmpxx -lgmp
./digit_jump 60 0 -t trace.txt 400000 && python3 holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/py/digit_compare.py trace.txt      # C++ against Python
./digit_jump 1700 0                                                             # the run to 10^1,271 steps
python3 holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/py/twin_turns.py check
python3 holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/py/twin_turns.py compare 50
```

## Pages

- [`pages/holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/explainer.html`](../../pages/holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/explainer.html)
- [`pages/holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/proof-status.html`](../../pages/holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/proof-status.html)
- [`pages/holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/stack-reduction.html`](../../pages/holdouts/1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/stack-reduction.html): DeepMind's stack reduction, run in the browser
