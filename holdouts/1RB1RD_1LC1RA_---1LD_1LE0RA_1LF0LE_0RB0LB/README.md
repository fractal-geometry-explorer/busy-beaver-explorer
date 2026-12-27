# 1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB

bbchallenge id 44742. One of the six-state holdouts whose halting from blank tape is open (group G07).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RD |
| B | 1LC | 1RA |
| C | --- | 1LD |
| D | 1LE | 0RA |
| E | 1LF | 0LE |
| F | 0RB | 0LB |

## What it does

The mirror image of the mechanism of 1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC (that README has the shared
description and tools). A *visit* is a step at which the head extends the tape to the right in state B; the tape,
read leftwards from the head, is then

    B>0  (10111010)^n  R  0^inf

a block of 8-cell words that grows at every sweep, and a region `R` that is transformed by a map independent of `n`
(up to the phase of the block, which has period 4: the depth a sweep reaches into `R` goes 7, 1, 7, x, with x
varying). The cells of `R` next to the block change at nearly every visit, deeper ones more and more rarely: a
chaotic counter that eats into a reservoir of `1010 1110` words. The tracker calls it "a wide shift-overflow bouncer
counter": the head shifts the block by a word each sweep, and what overflows from the busy stretch moves the
front deeper.

When the front reaches the far end there is an **event**: the whole block becomes new reservoir and `n` restarts.
Events so far, after visits 24 (`R` from 31 to 71 cells), 91 (77 to 213 cells) and **9,305** (229 to 18,659 cells,
at about step 2e8). The earlier README left open what the real machine does near visit 9,300, where the shortened
run stops being valid: the true run shows a third event of the same kind, and no halt.

In the new epoch the front advances about 16.6 cells for each doubling of the number of visits, so the 18,400
cells of reservoir last about **2^1100 visits** (2^1180 with the longer measurement below). The halting transition
is C0, reached only as `0 B>0` (B0 -> 1LC onto a 0): B must arrive on a 0 with a 0 behind it; the decode below
shows (in Lean) that this means E reading 0 after `1 0 0`, i.e. the far end of the tape.

## Decode (9 December 2026)

**Pairs.** At every visit the whole region `R`, read from the block to the far end, is a string of pairs `(x,1)`
(left to right): `a` = `01`, `b` = `11`. So the region is a binary string `x_1 x_2 ...` (bit 1 = `b`), and the
block is the same kind of string, the periodic word `a a b a` (`01011101`, left to right). The tape at a visit is

    0^inf  X 1 (01011101)^n  B>0          (X 1 = the region, then the block of n whole words)

**One sweep** (B0 -> 1LC at the new cell, then back home):

* *Leftward pass.* The head arrives on the right cell (the 1) of each pair in one of three *modes*, C, E or F:

  | mode | on `a` = 01 | on `b` = 11 |
  |---|---|---|
  | C | pair -> `11`, next pair in mode E | **turn** (D1 -> 0RA) |
  | E | pair -> `10`, next pair in mode F | pair erased to `00`, next pair in mode E |
  | F | pair -> `10`, next pair in mode C | **turn** (B1 -> 1RA) |

  So each `a` moves the mode one step round C -> E -> F -> C and a `b` is passed only in mode E: the pass goes on
  as long as every `b` comes after a number of `a`s of the right residue mod 3, and turns at the first `b` that
  does not. The block word `a b a a` (read leftwards) is passed in mode C and leaves the pass in mode C, so the
  block is crossed whatever `n` is (`block_left`). The partial word next to the region makes the region's entry
  mode depend on the phase of the block (the visit number mod 4): C, E, E, F.
* *Return.* From the turn the head goes back with small zigzags that launch new leftward passes (B0 -> 1LC), so a
  sweep can go deeper than its first turn; this part has no short description and is the chaotic counter. It
  reaches the block in state A and crosses it, restoring it and adding one pair (`block_right`).
* *Reservoir.* A fresh reservoir is the string `b a a a` repeated (read leftwards), i.e. the block word rotated:
  it is transparent to the pass in mode E (`reservoir_left`) and stops the pass at once in the other two modes.
  The counter eats it from the block side: the deepest point reached in epoch 3 goes 172, 220, 260, 300, 316
  cells at visits 2,467, 40,083, 186,131, 877,299 and 1,509,283 after the event, about **15.6 cells per doubling**
  of the number of visits.

`py/sweep.py` is this sweep at the level of pairs (the block reduced to 2 words): it agrees with the true run at
every one of 600 consecutive sweeps after visit 9,310 (`py/verify_sweep.py`).

**The sweep map ignores the block (Lean).** `lean/Macro.lean`, theorem `sweep`: if the run of the region alone,
started in state C on `X 1 | 1 T`, comes back in state A onto `T` after `s` steps without ever looking at `T`, then
for every `n` the visit `X 1 (01011101)^n B>` goes to the visit `X' 1 (01011101)^n B>` in `20n + 2 + s` steps.
`c/sweepcheck.c` checks that every sweep of the run has this form: all sweeps of the true run up to visit 9,400
and of the cut run up to visit 4,000,000 except the six *event sweeps*, after visits 1, 5, 24, 91, 94 and 9,305.

**Events.** In an event sweep the return reaches the block in state D instead of A: the block is turned into
`b`s and, in the next sweeps, into a fresh reservoir `(b a a a)^*`; the old region becomes the *tail* at the far end.
This happens when the counter's passes have reached the far end of the region. Epoch 3 (since visit 9,305) has
a region of 18,659 cells of which about 18,400 are fresh reservoir: at 15.6 cells per doubling the passes reach the
far end after about **2^1180 visits** (about 10^710 steps).

**Where it can halt (Lean).** `halts_iff_pattern`: the machine halts from blank tape iff it reaches E reading a 0
with the cells 1, 0, 0 to its left (then E0, F1, B0, and C reads 0; `halt_pattern`). Inside a region of pairs there
is no `00`, so this needs the far end. In pair terms: a leftward pass that arrives in mode F on the *leftmost* pair
and finds an `a` (`01` with blank tape left of it) halts. The other way is the far-end *rebuild*: when a pass in
mode E erases a run of `b`s down to the blank, the head works for a while in the erased zone, and every halt seen
in the models below happens there, with the tape `0^inf 0 1 E>0 0 0 ...`. From blank tape the true run has
touched the far end at 11 sweeps (the left end of the tape moved after visits 2, 5, 6, 9, 13, 25, 28, 92, 95, 9,306
and 9,309) without a halt.

**Odds.** `c/small.c` runs the real machine from a random region of 16 pairs with the block cut to 2 to 5 words,
so that far-end contacts come often. In 1,500 runs the chance that a contact halts falls from 18% at the first
(a random far end) to 7%, 1.2%, 0.6% (contacts 3 to 5), 0.45% (6 to 11) and **0.26% from the 12th contact on**
(8 halts in 3,112), when the far end has been rebuilt by the machine many times. The machine-made far ends of the
true run and of the blank-start small-block runs (about 70 contacts) never halted, which fits a chance of this
size and does not exclude zero. If the chance per contact stays near 0.3% and each epoch ends with a few contacts,
the machine halts with probability 1 in the long run but only after hundreds of epochs, each exponentially longer
than the one before: there is nothing to hunt, and if it halts there is no non-halting proof to find.

## A visit is one recursive rule (27 December 2026)

Read the whole tape at a visit, block included, as a list of bits `x_0 x_1 ...` (the first cell of each pair, nearest the head first). Three moves act on such a list from its near end:

| move | on `0 rest` | on `1 rest` |
|---|---|---|
| `b` (head comes in state B) | `0 d(rest)` | `1 rest` |
| `d` (state D) | `1 e(rest)` | `0 rest` |
| `e` (state E) | `1 b(rest)` | `0 d(e(rest))` |

**One visit is `xs -> 0 d(xs)`**, for every list on which `d` ends before the end of the list (Lean, kernel: `Act.run`, `visit_next`, `lean/Moves.lean`). So the counter does have a law, which earlier versions of this page said was missing:

* The first k bits never depend on the bits behind them. (Tested first by changing the deep bits, then a theorem: the rule never looks back.)
* The block of words `0100` is left alone, and four visits add one word to it and do `d, e, e, d, b` to the rest (`visit_block`, `period`).
* A deep pass still cannot be predicted by a formula. Rows of up to 7 moves all act differently (3^7 of them, tested on the first 10 bits), and the rows sent on to bit 40 contain
  about 2^n different pieces of length n, up to n = 8. The first bits come back with periods that double about once per bit. So the counter is a mix of independent moves, and the next event is still out of reach.

`lean/MovesRun.lean` turns the rule into a program (8 bits at a time with a table; the first 32 bits return after 2^26 rows and are followed once) and proves it sound (`no_halt`). `lean/MovesRunBig.lean`: **no halt in the first 10^23 steps**,
2.04·10^11 visits after visit 9,312 (`native_decide`, `lean/check_big.sh`, about 16 minutes).

`tools/tilerules` finds rules of this kind from a table and was run on all open machines.

## Status

Open (cryptid: a chaotic counter, and a small chance of a halt at each of an unbounded sequence of ever rarer
far-end contacts).

- **Kernel:** `lean/Blank.lean` (halting configurations, 10^4 steps); `lean/Rules.lean` (the pair rules of the
  leftward pass `c_a c_b e_a e_b f_a f_b`, `block_left`, `block_right`, `reservoir_left`, generated by `py/rules.py`);
  `lean/Macro.lean`: `sweep` (the sweep map acts on the region alone, for every block length) and
  `halts_iff_pattern` (halts iff E reads 0 with 1, 0, 0 to its left).
- **native_decide:** `lean/Blank.lean` (10^7 steps).
- **Computed (trusted):** every sweep is an instance of `sweep` except the six event sweeps (`c/sweepcheck.c`:
  exact to visit 9,400, then with the block cut to 10 words to visit 4,000,000); the region is a string of pairs at
  every visit; `py/sweep.py` agrees with the true run (600 sweeps). `resetsim` and `rvis` (sibling folder) as before:
  the cut run agrees with the true run at the first 8,000 visits; the true run passes the event after visit 9,305
  without a halt; no halt in 1.87e12 steps (accelerated run).
- **Heuristic:** the front speed (15.6 cells per doubling) and the 2^1180 estimate; the chance per far-end contact
  (about 0.3% after burn-in, from the random-region model).
- **Kernel (27 December):** `lean/Moves.lean`: a visit is `xs -> 0 d(xs)`, the block is inert, four visits (above).
- **native_decide (27 December):** no halt in the first 10^23 steps (`lean/MovesRunBig.lean`).
- **Open:** which far-end contacts halt, and what the counter has done to the tape by then.

```sh
gcc -O2 -o sweepcheck holdouts/1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB/c/sweepcheck.c
./sweepcheck 9400 9400 10 4000 && ./sweepcheck 9310 4000000 10 2000     # the form of theorem sweep, and pairs
gcc -O2 -o vsim holdouts/1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB/c/vsim.c
python3 holdouts/1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB/py/verify_sweep.py ./vsim 9310 600   # pair sweep vs true run
./vsim 9310 4000000 10 0 9310 | awk '{d=$3-$2} d>m{m=d; print $1-9306,d}'                        # depth records
gcc -O2 -o small holdouts/1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB/c/small.c
PERRUN=1 ./small 16 1500 2 60 400000 11 | grep '^run'        # random-region model (about 5 minutes)
python3 holdouts/1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB/py/rules.py > holdouts/1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB/lean/Rules.lean
```

Earlier commands:

```sh
gcc -O2 -o resetsim holdouts/1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC/c/resetsim.c -I tools/c
./resetsim 1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB R B 10111010 10 1 8000 check
gcc -O2 -o rvis holdouts/1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC/c/rvis.c
# the true run: the visits at which the length of R jumps
./rvis 1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB R B - 10111010 100000 1 1 9400 0 | awk '{d=$4-p; if(d>20||d<-20) print; p=$4}'
# the shortened run from the true configuration at visit 9,320
./rvis 1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB R B - 10111010 10 4 9320 4000000 0 | tail -1
```

## Next steps

The law of a sweep is known (above), and it mixes, so no jump to the next event is in sight. For the halting question the far-end rebuild is the place to look: it is a small process on an erased zone, and a description of
which erased runs and tails lead to `0 0 1 E>0` would turn the 0.3% into an exact statement about the tail of epoch 3.

## Pages

- [`pages/holdouts/1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB/explainer.html`](../../pages/holdouts/1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB/explainer.html)
- [`pages/holdouts/1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB/proof-status.html`](../../pages/holdouts/1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB/lean/check.sh
```
