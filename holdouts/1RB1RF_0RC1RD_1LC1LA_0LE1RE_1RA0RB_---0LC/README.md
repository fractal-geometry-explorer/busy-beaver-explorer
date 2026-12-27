# 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 175438. A six-state holdout of group G13. Family: **recursive counter riding a growing wall**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RF |
| B | 0RC | 1RD |
| C | 1LC | 1LA |
| D | 0LE | 1RE |
| E | 1RA | 0RB |
| F | --- | 0LC |

## Decided outside: it never halts (26 December 2026)

[emmarion/bb6-175438](https://github.com/emmarion/bb6-175438) (Eric Marion; written by AI agents under Marion's direction;
[doi:10.5281/zenodo.25651734](https://doi.org/10.5281/zenodo.25651734)) proves in Coq that the machine never halts. We rebuilt
it from source at commit `0aedd0ad` with Coq 8.20.1 on Linux: 8,749 files and 17 of busycoq's, about 12 CPU hours, no error, no axioms.

- **Our own statement.** `coq/Own.v` defines the machine again (own table, a tape `Z -> bool`, own step function) and proves that
  their theorem implies `forall n, run n start <> None`; `coq/OwnFinal.v` applies it. Also no axioms. `coq/check.sh` repeats everything.
- **How it goes.** The run is cut into levels, each a deeper stack of counters. The blank tape reaches level 18, and every level
  k >= 18 leads to level k+1 in at least one step, by four cases for k mod 4.
- **Not checked.** `coqchk` was not run, and the lemmas were not read one by one.

The rest of this file is this repository's own work, written while the question was open.

## What it does

One of three G13 machines with the same behaviour (with `1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA` and `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA`).
After a short start the tape is: debris on the far left, a solid **wall** of 1s, and right of it a short **list**
of blocks. The head shuttles between the wall and the end of the list; each return to the wall makes the wall 3
cells longer, so the tape grows linearly while the list stays short (82 cells after 10^9 steps).

At each visit of the head (state E) to the cell right of the wall, the tape right of the wall is a list of
blocks `1^(3k) 0` (k = 0: an extra 0) and a tail `1^(6+3j)`, written `k1 k2 ... kn Tj`. On the way right each block
`1^(3k) 0` is rewritten as `1^3 0 (1^2 0)^(k-1)` and on the way back as `1^(3k) 0` again.

### The pass map (conjectured, checked)

From one wall visit to the next:

- no 0 in the list: `... Tj -> ... j T0` (j >= 1), `... T0 -> ... 0 T0`;
- otherwise, at the first 0, with n the entry before it: `n 0 X -> (n-2) 1 f(X)` for n >= 2, where
  `f(T0) = 1 T0` and `f(1 Y) = 2 step(Y)` (the part after the empty block takes one step of the same map);
- `a 1 0 T0 -> T(a+1)` and `a 1 0 1 Y -> (a+2) Y`.

So the list is a counter whose digits are counters (each deeper rule fires about half as often). `py/passmap.py`
(with `c/blkev.c`) checks the map on every wall visit: in the first 10^9 steps 1,901,400 visits follow it
(1,901,400 after one pass, 0 after two or three, the intermediate visit being in another state), and
0 passes reach the wall, where the map does not apply. At the end the wall has 5,706,542 cells and the
list is `1 1 2 1 7 3 3 2 1 1 T0`.

### The wall and collapses

When the first 0 is next to the wall, or `a 1 0` has the wall as `a`, the wall takes part. In
`1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` this caused a collapse at step 1,858,969: the list became `1 T0`, the
tail swallowed the wall, and the head swept left over older walls of lengths 8192, 2048, 512, 128, 32 (ratio 4),
erasing them into markers `1^6 0^(2*4^k - 2)`, before a new wall started. So the run has epochs.

### Halting

The machine halts if and only if the run reaches E>0 1 0 (Lean, `halts_iff_crit`). F is entered only by A1 = 1RF; A is entered by C1 = 1LA, which leaves a 1 right of the head, and by E0 = 1RA. So the only halt is E>0 1 0, 1 A>1 0, 1 1 F>0.
In 10^9 steps E reads a 0 exactly 73 times: 69 times followed by 0 0 0 (last at step 459,739), once by 0 0 1 (step 2,506), 3 times by 0 1 1 (last at step 241,338); never by a 1.

## Phase 3 results

`lean/HaltIff.lean` (hand-written, kernel): `halts_iff_crit`: HaltsFromBlank <-> the run reaches a configuration
`E>0 1 0`. The proof is the invariant `Safe` (while no such configuration has occurred, A on a 1 has a 1 on its right and F reads a 1),
kept by every step from a non-critical configuration (`safe_step`).
`c/crit.c` counts how often state E reads a 0 and what is right of it (numbers above).

## Three phases, a run past 10^22 cells, and what a halt needs (25 December 2026)

**What a halt needs (Lean, kernel).** `lean/ThreeOnes.lean`, `halts_needs_three`: before the halting pattern `E>0 1
0`, the run must reach `E>0 1 1 1 0`, a 0 in front of exactly three 1s. The invariant (`Solid`) says that no single 1
stands between two 0s to the right of the head; only that configuration breaks it.

**Next to the machine that is proved.** Read by hand, this table makes the same moves as busycoq's proved
`1RB0LA_1RC---_0LD1RD_1RA0RE_0RF1RC_1LF0LA`, with that machine's C, D, E, F for this one's D, E, B, C, except where E
(its D) reads a 0. This is the place where the two open siblings differ from it too. `py/same_run.py` checks an
equivalent table written in those names against the machine: head and whole tape agree at the first 30,000 arrivals in
state D.

**Three phases of one counter.** In front of the wall stands the siblings' base-4 counter (digits as pairs of blocks).
It counts in three phases with the same digits and different right ends: the head turns with D on a 0 and two cells of
blank are used per increment (the phase of busycoq's lemma `count_maxQ`); with B on a 0, also two cells; or with E on
a 0, four cells. `c/jumpsim3.cpp` jumps all three to the word 2...21 of the digits that change. The second and third
jump were found from the run and are not proved. Of the short ones, 155 were replayed step by step by `check 3e5 300`
(1,000 in a longer run of an earlier version), none wrong.

**The run.** Full counters come with 5, 6, 11 and 38 digits; at the last one the wall has about 2^73 cells. No halt in
5·10^7 moves of the simulator, on a tape of more than 10^22 cells, so after more than 10^22 steps (by the jumps, not
proved). Between full counters the machine restarts in front of the marks `1^6` and old counters that the last epoch
left, as the sibling `1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA` does; they pile up on the right. busycoq's proof
needs a clean tape there, so it does not carry over.

**How close to a halt.** In the first 4·10^7 moves E reads a 0 directly in front of 1s only twice outside the jumps,
both times six 1s. Inside a jump of the third phase it always has at least three more 0s ahead. On made-up tapes `1 1
1 0 1 D>0` followed by gaps and runs of 2 to 13 ones, exactly three 1s do occur (600 of 6,000 tapes), and none of
those 6,000 halts. But tapes that begin with `D>0 1 1 0 1 1 1` can halt (2 of 20,000 in a plain simulation, after 199
steps), and `c/after_three.c` lists left sides for which the single 1 left behind is hit in state A, a halt: none with
a wall of 50 and up to seven blocks of 2 to 4 ones, 59 of 9,330 with blocks of 1 to 6. So the shape of the tape alone
does not exclude a halt.

**What is left.** Show that in the real run E never stands on the 0 in front of exactly three 1s, or that the single 1
this leaves is always absorbed there.

```sh
cd holdouts/1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC/c
g++ -O2 -o jumpsim3 jumpsim3.cpp && ./jumpsim3 run 2e7        # the full counters, about 1 min
./jumpsim3 check 3e5 300; ./jumpsim3 random 3e4 6000 5 4      # jumps replayed; made-up tapes
./jumpsim3 tape 1e6 0 2 1 3 23 7 8 5                          # a made-up tape that halts
gcc -O2 -o after_three after_three.c && ./after_three 7 2 4 50; python3 ../py/same_run.py
```

## A nearly identical tape does reach the pattern (25 December 2026)

Can one show that E never stands on the 0 of `0 1 1 1 0` in the real run? Not from the shape of the tape: changing one
number in it is enough to reach the pattern.

**The tape in question.** At move 5,150 of `c/jumpsim3.cpp` the head stands in state E on blank tape, with nothing to
its right. All that is left of the run are blocks of 1s, separated by single 0s (one gap has two): 12, 3, 2, 3, 2, 2, 2,
7, a wall of 1916, and the full counter 2, 512, 2, 128, 2, 32, 2, 8, 2, 2, 2, 2. `jumpsim3 stack` starts from this tape
with other numbers, one tape for each.

| changed | tried | the pattern occurs for | halts |
| --- | --- | --- | --- |
| outermost block (12) | 3 to 402, 10^6 moves each | 25, 29, 33, 37, 41, 45, 49 | none |
| wall (1916) | 1000 to 2999, 10^5 moves each | 2947 | none |

A simulation without jumps (`c/stack_plain.c`) gives the pattern too, at step 50,341 for outermost block 25, 53,355 for
33 and 58,129 for 49, at step 789,269 for the wall 2947, and never in 2*10^10 steps for the real numbers. The seven tapes were followed for 2*10^7 moves; the
pattern does not come back and none halts. So a proof that the pattern never occurs has to use the actual lengths.

**Why seven lengths, four apart.** A likely reason (not checked in detail): the third phase uses 4 cells per
increment, so tapes that differ by 4 cells do the same thing one increment earlier or later. The made-up tape `1 1 1 0 1 D>0 0^g 1^6` shows the same picture: of all g
from 2 to 1501 exactly 166, 170, 174, 178, 182, 186 and 190 lead to the pattern (60,000 moves each), and none of these
halts in 10^7 moves. A longer first gap is not enough either: 311 of 4,560 made-up tapes whose first gap is at least 198
show it (none halts), most of them with a run of seven 1s followed closely by runs of three.

**Restarts of the real run.** In the first 6.5*10^6 moves the machine restarts 266 times with the same left side `1 1 1
0 1 D>0` (`jumpsim3 restarts`). The first gaps are 0, 5, 29, 32 and 35, a few small ones at the start (1, 23, 24,
153), and large ones: 646,751, then 1.2*10^22, then 516,174,114 and 516,174,177 in turn. None lies between 154 and 646,750.
After that there is no restart up to 5.2*10^7 moves. The head uses up everything on the right, stands before
blank tape at move 18,816,665 (as at 5,150 and 20,995 before), and 3,835 more times between moves 38 and 46.5 million. The longest run of 1s or 0s seen has
about 2^192 cells (by the jumps, which are tested, not proved).

**No map on one number.** The moments on blank tape are not a clean start with one size as parameter. The older counters stay
on the left like a stack, are counted up in turn, and decide what comes next: this is why the outermost block matters.

**What is left.** Either a rule for the whole stack of counters that gives these lengths, or a reason why the single 1
that `0 1 1 1 0` leaves behind is always absorbed. The second looks more promising, since no tape here halts after the
pattern; but short made-up tapes that halt exist (last section), so it needs a condition on the tape as well.

```sh
cd holdouts/1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC/c
g++ -O2 -o jumpsim3 jumpsim3.cpp && ./jumpsim3 stack 1e6 3 402 1916     # about 2 min; the seven lengths
./jumpsim3 stack 1e5 12 12 2947; ./jumpsim3 restarts 2e6                # the wall 2947; the restarts
gcc -O2 -o stack_plain stack_plain.c && ./stack_plain 25 1916 1000000   # the same without jumps
```

## Status

Never halts (outside proof, first section). Our own part: Lean (`lean/Blank.lean`): the halting configurations, no halt in 10^4 steps (kernel) and 10^7 steps
(`native_decide`). Lean (`lean/HaltIff.lean`, kernel): the machine halts iff the run reaches E>0 1 0. Lean (`lean/ThreeOnes.lean`, kernel): that needs E>0 1 1 1 0 first. C: no halt in 10^9 steps. The pass map: trusted computation for 10^9 steps, not proved.

## Later

1. Prove the two sweeps in Lean with `bbtools.seqtm` (a list of blocks `1^(3k) 0` crossed rightwards becomes
   `1^3 0 (1^2 0)^(k-1)` blocks, and back), then the end-of-list rules, then the pass map by induction on the list.
2. Classify the passes that reach the wall and find the restart rule. Seen so far: the first entry of the list becomes an empty
   block, the whole wall is erased, the head restarts at the left end of the tape and the new structure later absorbs the old
   list (walls and markers of sizes 2*4^k appear on the way). By `halts_iff_crit` a halt needs E>0 1 0; in the machine
   1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA state D reads a 0 only in these restarts, so the proof has to show that a restart
   only ever shows D the words 0 0 0 0 and 0 1 1 1. Derive the restart from the machine; too few have been seen to fit a rule to data.
3. Look for a closed form of the counter (the frequencies halve with depth), which would give the exact growth law.
4. The whole-tape frame-map method of 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC does not apply as it is, for the same reason as for 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA: the list of blocks grows and every pass crosses all of it.

5. Port the pass relation of the sibling 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA (its `lean/Sweeps.lean`, `PassTail.lean`, `PassRules.lean`,
   `PassRel.lean`: both sweeps and most of the pass map proved for every list, the recursion handled as a bounce inside one
   rightward sweep). The structure of the proof carries over; the unit runs and the fixed turns have to be found again for
   this machine's table (simulate each turn, state it with `app` words, prove it by `rfl`).

## Pages

- [`pages/holdouts/1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC/explainer.html`](../../pages/holdouts/1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC/explainer.html)
- [`pages/holdouts/1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC/proof-status.html`](../../pages/holdouts/1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC/lean/check.sh
python3 holdouts/1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC/py/passmap.py 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC 1000000000   # the pass map, ~1 min
gcc -O2 -o /tmp/crit holdouts/1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC/c/crit.c && /tmp/crit 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC 1000000000 E   # how often E reads a 0 (add `show` for the tapes)
```
