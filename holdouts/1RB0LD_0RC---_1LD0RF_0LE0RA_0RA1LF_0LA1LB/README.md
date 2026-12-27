# 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB

bbchallenge id 2336. One of the six-state holdouts whose halting from blank tape is open (group G11, family **two-ended counter, (011)^n left / 10 right**). The pages are built from [`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LD |
| B | 0RC | --- |
| C | 1LD | 0RF |
| D | 0LE | 0RA |
| E | 0RA | 1LF |
| F | 0LA | 1LB |

## Status

Open. Lean: **no halt in the first 10^5000 steps** (`lean/LazyRunBig.lean`, `native_decide`, `lean/check_lazy.sh`, 4 minutes);
a halt can only follow an overflow of the stack counter (`lean/Overflow.lean`, `halts_iff`, kernel); the halting configurations and bounded runs (`lean/Blank.lean`); the halting contexts `A> 0 1` and `1 F> 1` and 9 shift rules (`lean/Rules.lean`, kernel); the converse, that every configuration halting one step later is one of the two (`lean/HaltPred.lean`, kernel). C: no halt in 20,000,000,000 steps.

## What it does

The left end is a run of 011 after the head's cells (A>0 0 1 (011)^n), one copy longer at each visit to the left end (13 at step 1,530,193,864, 14 at step 1,815,265,479). The right end is a run of 10. In between lies an irregular word of 10, 110 and 1000. No exact rule has been found.

Halting: The halting transition is B reading a 1. B is entered from A reading a 0 (A writes 1 and moves right), or from F reading a 1 (F writes 1 and moves left), so the machine halts exactly from A> 0 1 or 1 F> 1 (Lean: halt_ctx, halt_ctx_F; the converse, that nothing else halts one step later, is halt_pred_1 in lean/HaltPred.lean, and halts_blank_pred_1 says a halting run from blank passes through one of the two). In the first 109 steps A never had 0 1 under and after it (its contexts are 0 0 and 1 0), and F reading a 1 never had a 1 on its left (ctxcount M 1e9 F 2 -1: 0 0, 0 1, 1 0). No near misses at all.

Two local laws hold throughout the first 10^9 steps: the cell right of A is always 0 (225,806,362 times), and F
reading a 1 never has a 1 on its left; the halt is exactly a break of one of them (`A> 0 1` or `1 F> 1`). Inside the
tape the runs of 1s have length 1 or 2 and the runs of 0s length 1 to 6 (300 tapes sampled every 1,000,003 steps).

Automata tried: `../1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE/c/far.c` (finite automata reduction) finds no
certificate with a DFA of at most 7 states on either side; `bbtools.ctl` with windows of 4–8 cells finds abstract
halts through `1 1 1`, which occurs on the real tape only rarely (first at step 5,506 at the left end).

## Files

- `py/d1variants.py` writes `lean/D1Variants.lean` (the odometer rules of this machine and its six D1 variants):
  `python3 py/d1variants.py --lean`.
- `lean/rules.py` writes `lean/Rules.lean` (the halting context and the shift rules, proved by `bbtools.symtm`):
  `cd lean && python3 rules.py > Rules.lean`.
- `lean/Calls.lean`, `lean/CallsRun.lean`, `lean/CallsRunBig.lean` (by hand): the simulator that makes whole calls, and its runs.
- `lean/Overflow.lean` (by hand): the stack as a counter (`cap`, `call`) and `halts_iff`, a halt only after an
  overflow, on the token rules of `lean/D1Variants.lean`.
- `py/overflow.py` jumps from one overflow of the stack counter to the next with exact step counts
  (`check`, `run N`); `py/overflow_240.txt` is its table of the first 240 overflows.
- `py/halt_pred.py` writes `lean/HaltPred.lean` (every configuration that halts after exactly k more steps, k = 1, 2;
  shared by the batch): `python3 py/halt_pred.py 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB 1 2 > lean/HaltPred.lean`.
- The near-miss counts come from `c/ctxcount.c` and `c/forbid.c` in
  [`../1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c`](../1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c) (shared by the
  batch): `./ctxcount M 1e10 S 3`, `./forbid M 1e10 S:111`.

## Same turns as `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`

With the states of `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---` renamed (E, F, B, C, A, D to A, B, C, D, E, F), its table is this one except in D1 (`0RC` there, `0RA` here) and E0 (`1RC` there, `0RA` here). Every record turn from the third on has the same side and width as the other machine's, shifted by one cell
(58 of 58 shared turns; turns 53 to 60 were predicted from `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---` and then found in `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB`, the last at 2.87·10^12 steps). The tapes at the turns agree at both ends (the right 65 to 88
cells and the left 8 to 54) and differ in the middle, and the step counts are in ratio 0.82 to 3.5, so the
relation is not a cell-level simulation; on perturbed tapes the two sometimes halt differently. Details:
[REDUCED_EQUIVALENCE_SCREEN.md](../REDUCED_EQUIVALENCE_SCREEN.md), section on the F02/F03 pair. Heuristic.

Both machines are counters of the same Collatz-like kind: base-3 digits (`110` words) linked by sections of binary
words that pass carries on at the rate 3/2^k (measured: k = 2, 3, 4, 6), so the next carry depends on a residue that
changes with every pass. Same section, same rate, different middle words, which is why the turns agree but the
tapes do not. Measured with `py/visits.py` of `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---` (machine as third argument)
and `tools/py/eqvscreen/sections.py`; output `py/visits_5.28e8.txt`.

**Digits and the turn law (25 December 2026).** `lean/Digits.lean` (kernel) proves for this machine the digit rule and the exchange
rule of `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`: base-2 digits `1010`, `1000`, base-3 digits `101`, head in state C going
right and F coming back. Only one move differs (`z_T2'`). In a jump simulation both machines agree at 6,376 turns, and one
number decides each turn; see "The turn law" in the [other README](../1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/README.md)
(`py/twin_turns.py` there). Measured, not proved, so the two questions stay separate.

## How far the known halt is (25 December 2026)

`lean/Digits.lean` proves need(W) >= 2^u / 3^T for every word W with u digits `1000` and T digits `101` (`need_lower`). So when `0111`
is made and 2^u > 3^T to its right, the visit comes back without a new defect and this halt does not happen (`safe`).
In the run of `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---` this held all 67 times `0111` was made up to 10^120 steps, and u - 1.585 T grew from 4 to 386.

The two sides are in balance only near the left end, so this halt needs a defect that has passed almost all T. Defects are absorbed
long before: after about 30 T on average and at most 51, on tapes of up to about 2,200 T (`py/defect_depth.py` in the folder of
`1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`, both machines). Beyond 30, each further T is passed with probability about 0.8, so with
over 4,000 T on the tape after 6,376 turns the chance is below 10^-300. Heuristic.

**Why this is not a proof.** Whether a defect passes a T depends on how often that T was visited modulo 3, that is, on digits of
numbers like 36^k / 3^n. A proof must exclude that these digits ever line up along the whole tape, which looks like the open questions
on the digits of powers of 2 in base 3. The halts outside this one (outer modes of the stack reduction) are not covered by this argument, but `halts_iff` in `lean/Overflow.lean` puts every halt after a counter overflow, so they too need a halting word to line up there.

## The odometer law and the six D1 variants (5 December 2026)

DeepMind's odometer reduction (cryptids, `Accelerations/OdometerReduction/`) reads the tape as a stack of tokens
L0 = `0010`, L1 = `1010`, L2 = `110` right of the head and a stream left of it. In state A on the stream: `0` turns
back to the stack (a decrement), `11` becomes `00`, `100` pushes L2, `1010` pushes L0, `10110` pushes L1, `10111`
halts. In state C on the stack: L0 becomes L1, L1 is popped with `0010` put back on the stream, L2 is popped with
`010` put back, the empty stack puts `10` back. L2 divides the capacity by 3; a drained L2 comes back as `010`, `110`
or `100` by the capacity mod 3.

`py/d1variants.py --lean` derives these rules for this machine and for the six machines that differ from it only in D1
(the mutation map's other bulk transition with six open variants) and writes `lean/D1Variants.lean`, 87 rules proved by
evaluation. Only the `11` rule uses D1. D1 = 0RD keeps every rule, and busycoq proves it equivalent (`Eqv_v3.v` TM250).
D1 = 0LE, 0RF and 1RB push `110` as L2 at once, so the base-3 digit loses a value; busycoq's LongLoop decider proves
0LE and 0RF never halt (`LongLoopv3.v` TM11, TM3; 1RB ⇔ 0RF). D1 = 1LF and 1RD become bouncers (`SBCv8.v`). No
argument over the family covers this machine. Details:
[bulk-variant-families.md](../recent-proofs/followup/bulk-variant-families.md).

## The halt can only follow a counter overflow (24 December 2026)

Brainstorm item 13 of 24 December asked for a closed set of small windows that keeps A away from `A> 0 1`. There is
none of the sizes tried, and the reason is now clear: the two "local laws" are not local.

**No closed window set.** An n-gram closure on the proved token rules (stack windows of 1 to 6 tokens, stream
windows of 5 to 16 bits, the rest of each side unknown) reaches the halt at every size. The stream really does
contain `10111` (for example the stream prefixes `0010111` and `1010111` occur in the run); what keeps the machine
alive is how the stream is cut into items, and that cut is set by arithmetic on the whole stack.

**The stack is a counter.** A 0 on the stream is a call that adds one to the stack: token L0 becomes L1; L1 becomes
L0 and passes one call down; L2 stays and passes three calls down. A call that does not reach the bottom of the stack
puts back exactly what it took (L1 comes back through `0010`, L2 through `010`), so it changes neither the shape of
the stack nor the way the rest of the stream will be read. Only a call that reaches the bottom (an *overflow*, the
rule `l_nil`) puts `10` in front of what is left, and that shifts the reading: what would have been read from
`1` is read from `101`. So a halt (`1011` then `1`) can only come out of the shift after an overflow. This is now
proved in Lean (next paragraph).

**In Lean (`lean/Overflow.lean`, kernel; axioms propext, Classical.choice, Quot.sound).** `cap s` is the stack's
room: L0 gives `2c+1`, L1 gives `2c`, L2 gives `c/3`, the empty stack 0. `call` proves, by induction on the stack,
that a call on a stack with room `c+1` reaches state A on the unchanged stream with a stack of room `c`, and that a
call on a stack with no room ends at the empty stack (an overflow). So between two overflows the machine is just a
number and a stream. `Dies c W` says that this number system, reading `W` with room `c`, meets `10111` before a call
finds no room (six rules, one per token rule). `halts_iff` states:

    HaltsFromBlank ↔ ∃ n X, steps n init = some (Cl [] X) ∧ Dies 0 (cons true (cons false X))

The machine halts from blank tape exactly when, at some overflow (state C on the empty stack, stream `X`), the number
system started with no room on `10X` dies. The question is now about the streams at overflows only. The rule `11`
hides a call as well. None of its 21,818 call sites in the first 240 streams is dangerous, so the 102 dangerous
sites below are all calls on a plain `0`.

**Overflows are rare and the run can jump between them.** `py/overflow.py` does every call that stays above the
bottom by arithmetic on the digits, with its exact cost in steps, and runs only the overflowing calls rule by rule.
`python3 py/overflow.py check` compares it with the rule-by-rule token run on the first 20 overflows (steps and
streams) and checks on the machine itself that those steps are overflows; the C simulator confirms overflows 22 to
27 (steps 10,021,352, 170,930,494, 512,759,398, 1,427,788,552, 2,832,377,640 and 29,258,603,276: state C on a 1
with blank tape to its right). `py/overflow_240.txt` (`python3 py/overflow.py run 240`, 3 minutes) lists the first
240 overflows: **no halt up to overflow 240, about 10^135 steps**. A longer run of the same code reached overflow
352 without a halt. This is a computation by an unverified accelerator (trusted, not proved).

**The same jumps in Lean (27 December 2026).** `lean/Calls.lean` proves (kernel) a simulator that makes a call in one pass over the
stack (`calls_sound`), also a call that overflows (`over_sound`), with a lower bound for the steps. `lean/CallsRun.lean` runs it to
10^100 steps, `lean/CallsRunBig.lean` to 10^300 steps. At overflow 240 it counts more than 2^444 steps, in line with the table.

**Two pushes more at each overflow** (measured). Read with `10` in front, the stream at overflow k pushes L0 or L1 exactly
2 k - 11 times, for every k from 12 to 200. They stand in the front part, in long runs with few L2 between them (16 at overflow 200);
behind them come only calls and L2 (229 there). So the room at the end of the front part is about 2^(2 k) divided by a small power of
3, and a halt would need a push to travel back over most of the L2. How far one travels depends on the room modulo 3, as
described above for the defects, so this gives no proof.

**What a halt would take.** At an overflow the stack is empty, so the stream is the whole state. Reading it
gives a list of pushes and calls. A call site is *dangerous* if an overflow at that call would shift the rest into
`10111`. In the first 240 overflow streams there are 11,457 call sites and 102 of them are dangerous, at most one per
stream. They are passed with a great deal of room: the stack could take at least 2^(1.7 k) more calls when the
dangerous site of overflow k is passed (for k from 100 on; 442 bits at overflow 239). From overflow 7 on the whole
stream is always used up and the next overflow falls in the blank tape beyond it, where it is harmless (the stream
there is `000...`, read as push L0). The stream grows by 11 bits (169 times) or 14 bits (60 times) per overflow.

**Why this is not a proof.** Each stream has a head of long runs of L0 (capacity doubles with each) and a tail of
calls and L2 (capacity divided by 3 with each L2). The tail is about as long as it takes to use the capacity up: at
overflow 66 the capacity rises to 2^113 and is back to 2^12 at the end of the stream. A proof has to show that the
tail never uses the capacity up before a dangerous site, a statement about how powers of 2 and of 3 interleave, like
the other Collatz-like machines. The dangerous sites sit near the start of the tail, where the room is largest,
which is why the margin grows; a proof would need that as a lemma (non-L2 pushes occur only near the start of the
tail) together with a lower bound on the capacity there.

## Calls put off until the next overflow: no halt in 10^5000 steps (27 December 2026)

Between two overflows the stack only grows, and by `lean/Overflow.lean` all that matters of it is its room, one number. `lean/LazyCalls.lean` uses this. Its simulator `run` keeps
that number, and next to every digit it only notes how many calls were made while the digit was on top. The digits themselves are worked out at the next overflow, in one pass down the
stack (`fin`): a digit L0 or L1 hands on half of its calls, a digit L2 three times as many. A call then costs one subtraction and not a pass over the stack. The largest number of
calls that one digit got is a lower bound for the steps since the last overflow, and `run` adds these up.

Lean proves this right for every stack and stream (`fin_sound`, `run_sound`, `runs_of_run`; kernel only). From blank tape:

- no halt in the first 10^60 steps, by the kernel alone (`no_halt_1e60`, `lean/LazyRun.lean`, about 20 seconds);
- no halt in the first 10^5000 steps, by compiled code (`no_halt_1e5000`, `lean/LazyRunBig.lean`, `lean/check_lazy.sh`, about 4 minutes).

This is further than the longest run before it (10^1509 steps, on DeepMind's reduction), which rests on an unproved program.
The same file, with the other stream rules, does the same for [`1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`](../1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/README.md). These are bounds only: they say nothing about later steps, and both machines stay open.

## Next steps

Show that `Dies 0 (10X)` fails for every overflow stream `X` (the open half of `halts_iff` in `lean/Overflow.lean`). That needs the two lemmas named above: that pushes other than L2 occur only near the start of the tail of an overflow stream, and that the capacity there stays positive. A closed tape language of small windows does not exist at the sizes tried, because the stream contains `10111` off the item boundaries.

## Pages

- [`pages/holdouts/1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/explainer.html`](../../pages/holdouts/1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/explainer.html)
- [`pages/holdouts/1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/proof-status.html`](../../pages/holdouts/1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh      # after scripts/setup-lean.sh
holdouts/1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/lean/check.sh
holdouts/1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/lean/check_big.sh      # 10^300 steps, 3.5 minutes
gcc -O2 -o tmrun tools/c/tmrun.c && ./tmrun 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB 20000000000
gcc -O2 -o ctxcount holdouts/1RB---_1LC1RF_0LE0RD_0RB0LC_1RD0LD_0RC0RA/c/ctxcount.c && ./ctxcount 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB 1e9 A 2
```
