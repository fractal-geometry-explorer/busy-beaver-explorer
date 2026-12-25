# 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB

bbchallenge id 180047. One of the six-state holdouts whose halting from blank tape is open.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LD |
| B | 0RC | 1LE |
| C | 1RD | 0LA |
| D | 1RE | 0RF |
| E | 1LF | 0LC |
| F | --- | 1LB |

A nested counter on the words b = `1^6 0` and c = `1^5 0`. One round of a phase is proved in Lean for all sizes. The
conversions between phases are described from simulation.

## What it does

- **Round** (`round`, Lean). From state A at the left end of `1 0 0 b c b^(k+2) 0 0 1^m`, the machine reaches state A
  at the left end of `1 0 0 b c b^(k+1) 0 0 1^(m+10)` in 80k + 307 steps, for every k, m and any tape to the right.
  In between it zigzags twice across the run of b's, re-encoding it in other 7-cell words. `zig` is half a round
  for any left part, and `cR1`, `cR2` and `dL` are the crossings.
- **Phase.** A run b^k next to 1^m is used up in k rounds and leaves 1^(m+10k). The block is then cut into copies of
  c, and the c's into a new run of b's and a new block. For example, around step 1.05·10^9, `1^40215` became
  `c^6703` and then `b^3351 0 0 1^16752`. Deeper in the tape there are more runs and blocks (e.g.
  `b^1788 0 0 1^8934` at step 6.6·10^8), so the counter is nested.
- **Gadgets.** The left end runs through several gadgets (`1 0 0 b c`, `1 0^6 c 0 0 c`, `1 0^4 b 1^3 b c`, …). They
  decide which conversion follows. Large conversions seen: c^94, c^151, c^343, c^638, c^1064, c^2338, c^6703,
  c^9773 (step 1,834,926,828).

## Does it halt?

The halting transition is F0. F is entered only from E0 (`1LF`), so a halt needs E to read a 0 with a 0 to its left.
A round never does that, so a halt could only come during a conversion. Open.

## Far runs, and what a halt would need (25 December 2026)

[`tools/runjump`](../../tools/runjump/README.md) keeps the tape as a list of runs of words with numbers of any size and jumps over whole
rounds. It was compared with a plain run on more than 60,000 tapes; it is tested, not proved.

- **No halt in more than 10^5,804 steps** (15 minutes). The deepest run known before was DeepMind's 10^1,242.
- **The tape stays short**: at most 40 runs, while the numbers grow to 5,800 digits. Typical tapes are a small gadget at the
  left end, then b^k, then a block of 1s, then one of three right ends.
- **The long numbers do not seem to matter.** With all of them multiplied at random by up to 100, or replaced by numbers from
  1 to 100, none of 400 tapes halted within 40 jumps over rounds.
- **The left end does.** With one short run made a little shorter or longer, 25 of 600 tapes halted. In all 25 the change was in
  the left part: 8 at the last run, 16 at a run of 0s, one at another run of 1s. None of the changes right of the head led to a
  halt. This fits `halt_untouched` below: a halt can only come at the left end.
- **No proof from this.** A search for a closed set of patterns (`tools/runjump/closure.cpp`) meets no halt at fine settings but
  does not close within memory (25 million patterns), and at coarse settings it lets in tapes that halt.

These are finite tests (`py/changed_tapes.py`). They suggest that the machine never halts, for a reason that sits in the left part of the tape.

## The run as a map on block sizes (25 December 2026)

`py/list_map.py` writes the tape as a list of numbers. Left of the head, a number a stands for `0 1^(a+1)`. Right of the head, a
pair (z, c) stands for `0 0^z 1^(c+3)`. Between them are the block `1^b` at the head and the pair the head is reading. The rules are
DeepMind's (see [OUTSIDE.md](OUTSIDE.md)). Here they run as a program: its first 20,000 list states occur in order, cell by cell, in the
machine's own run (`tape 20000`).

- **One way to halt.** The map halts in one rule only: no block is left of the head, and the head moves left through a last block
  `1^b` that runs out. For such a block the remainder of b mod 6 decides, tested for b < 400 (`halt`). It halts exactly when b mod 6 is 2 in
  state F, 5 in state C with one 0 after the block, and 4 in state C with two or more 0s after it.
- **The left end repeats itself.** Whenever no block is left of the head, the real run is in one of only 26 situations (rule, b, number of
  0s up to 3), and none has a halting remainder (`far 45`: tape past 10^160 cells). While two or more blocks are left of the head,
  the leftmost number is 0, 10 or 11 (first 2 million list steps).
- **The large numbers look free.** Lists of the usual form, (0,2) (0,3)^k (2,m) and one of the three right ends, with k and m
  random up to 10^14, never left the 26 situations: about 550 starts, each run until a number passed 10^33, about 96 million visits
  (`c/list_random.cpp`, `phases`, seeds 1 and 2).
- **Short random lists do leave them**, in about 7% of 780,000 starts (`words`, seeds 1 and 2). None halted in the next steps, up to 6,000 list
  steps in all. So a halt there takes more than one rare event.

All of this is computed, not proved. A proof needs the set of left parts that can occur, closed under the map. A rule about which pairs may
be next to each other is not enough.

## What the left part keeps (25 December 2026)

- **Only the first three runs matter, tested on real tapes.** On 36 tapes from the run, every short run left of the head was set to every small value
  (1 to 9 for 1s, 1 to 4 for 0s and words), 40 jumps over rounds each. All changes that led to a halt were in the first three runs of the tape. For the first
  run the remainder mod 6 decides: 3 halts when the tape starts with `1` or `1^6`, 2 halts when it starts with `1^11 0`.
- **The left end takes few shapes.** At every arrival at the leftmost 1 in the first 3·10^9 steps, the first three runs have
  one of only 17 shapes, all of them seen in the first 1,029 steps.
- **Behind the left end, the order of the words seems free.** Take a left end (`101`, `1^6` or `1^11 01`), any words b and c after it, the
  head in state E on the last cell, and any words b and c to the right (`c/word_tapes.cpp`). With 4 to 7 words on the left and up to 6 on the right,
  none of 91,440 tapes halts within 10^5 steps. With 4 to 40 on the left and up to 40 on the right, none of 3,000 random tapes halts within
  10^7 steps. With fewer than 4 words on the left a few do halt (for example `101 bcc`, head, `cbc`).
- **This is not yet a statement about the real run.** In its first 10^9 steps the real tape is never exactly of this form. There
  are always other blocks near the head.
- **No automaton found.** `tools/c/mergefar.cpp` grows a finite automaton for the left half by merging left halves that behave
  alike, and undoes the merges that let in a halt. Of 600 tested left halves, seven kinds cover about nine tenths, but the rest are rare one-off cases
  and the search does not settle: after 9 minutes it has 300 to 1,500 states and 34 to 173 open transitions (four settings).

A proof has to describe the blocks that a sweep leaves near the head, not only the words behind them. The next section shows that
not every such block is safe.

## The blocks, and the narrow shape (25 December 2026)

Written as in the block map: z.c is `0 0^z 1^(c+3)`. `py/narrow_shape.py`.

- **One way to start.** Each time the head turns right at the left end for good, the tape is a word of blocks behind one of three first blocks (3.2, 1.3, or 0.2
  behind `1^11`). In 38 million list steps with jumps, about 30 kinds of block occur.
- **Free blocks are not safe.** With any blocks 0.c (c mod 5 not 4) and 2.c (c mod 5 in 0, 2) behind the first one, random tapes almost never halt
  (none in 15 million starts with 15 of these blocks). But a directed search finds tapes that do: `1^11` 0.2 0.1 0.3 0.5 0.5 2.7 0.15 halts after 3,521 steps
  (`halt`, cell by cell). Every halting word found has 0.1 0.3 0.5 0.5 behind the 0.2.
- **Pairs of neighbours are not enough.** Starting from the pairs seen in the real run and adding the pairs that random words over them lead to, 143 pairs close with
  short blocks and none halts. With blocks of any length the pair 0.5 0.5 comes in as well, so this rule does not keep the bad words out.
- **The run returns to a narrow shape**, `1^11` 0.2 (0.3)^k 2.m and one of three ends. From 3,997 random starts with k and m between
  10^9 and 5*10^11, 3,993 came back to it, 4 were cut off after 400,000 list steps, none halted (`returns`, seeds 1 to 4). All nine
  moves from end to end occur.
- **The shape can sit inside itself.** On the way back a second and a third 0.3^k 2.m can stand in front of the same end, each level rarer than the last. So the
  shapes in between are not a short finite list, and a proof by cases over them does not finish as it stands.

Whether it halts comes down to a map on the numbers k and m and this stack of nested shapes. A halt would need short blocks like the bad ones above to
appear at the left end. That has not been seen, and it is not excluded.

## From one return to the next (25 December 2026)

`py/arrivals.py`. An arrival is the first start at the left end whose word is a front, (0.3)^k, 2.m and a new end; V = m + 10k. The front 0.2 is the narrow shape.

- **The end moves in a circle**, 1 to 2 to 3 to 1, one place per step. Only fronts with a side count (below) sometimes skip a place.
- **From the narrow shape V mod 12 fixes the whole step**: V goes to (5V + b)/4 with b and the next front read off a table of 36 rules (`table`, each on
  24 random starts). In the 4 of 12 remainders with front 3.2, 1.3 or 1.3 0.1 0.2 the next arrival leads straight back to the narrow shape. So a third of the returns are one step long.
- **Without a side count there are 43 fronts.** Starting from the narrow shape and following every front, end and value of m - 5k (from -83 to 40) with 60 random k each, no
  other front without a side count appears. All 14,580 starts arrived, none halted (`fronts 60`). V grows by 5/4 or 35/24.
- **Or a number is put away.** In the other steps V takes the factor 5/6 and a second number, V/36 or V/18 or so, stays in the front as a side count until later steps
  use it up. 139 such fronts are one step away from the 43, and further steps can put away more. This is the stack of nested shapes, and it has no bound that we know.
- **The real run agrees.** In 974 arrivals of the run from blank tape, up to a V of 137 digits, all 701 steps that start without a side count and with k above 10^5 went to the front
  and end that the same remainders give for a different k, and all 526 of them that also end without one had exactly the predicted k and m (`real 60`).

So the return is a map like the Collatz map: remainders choose among a few growing factors, plus a stack. No remainder tried leads to a halt. That is no proof, because fronts with
side counts are only covered by random runs, and because the rules are tested, not proved.

## For later

- Do the same for the fronts with side counts: treat each side count as a stack entry and list the steps that put one away and take one back. If those pieces close up as the 43 fronts do,
  the machine is a finite list of rules with a stack, and the question becomes whether any rule can reach the bad blocks 0.1 0.3 0.5 0.5.

- List the gadgets at the left end and prove each conversion (1^M into c's, c's into b's and 1s) with symtm, for all
  sizes. This gives a map on the counts and the gadget, which can then be iterated with exact integers to look for
  the E0-then-F0 pattern.
- Use `bbtools.cycles` with block size 7 to accelerate the runs past 10^10 steps.
- Tried on 12 November 2026: the generic accelerator `holdouts/1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---/py/accel.py`
  with block size 7 gives no real speed-up here (3·10^8 steps in 30 s, with either bounce setting), because a phase
  is not a repeated bounce at one end. A dedicated run-length simulator is needed, in the style of
  `holdouts/1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB/py/accel.py`: cross a run of b's in one move with the proved
  `zig`/`cR1`/`cR2`/`dL` crossings, and jump over the k rounds of a phase. The halting pattern to watch for is
  E reading a 0 that has a 0 on its left (E0 -> 1LF, then F0).

## Files

- `py/list_map.py`: the map on block sizes, its check against the machine, the halting remainders and the situations at the left end.
- `c/list_random.cpp`: the same map with cycle jumps from random lists.
- `c/word_tapes.cpp`: tapes made of the words b and c behind a left end, all of them or at random, and how many halt.
- `py/narrow_shape.py`: three halting tapes with a usual left end, and the returns to the narrow shape from random k and m.
- `py/arrivals.py`: the step from one arrival to the next, the 36 rules, the 43 fronts, and the comparison with the run.
- `py/changed_tapes.py`: changes the numbers on real tapes at random and counts halts (needs `tools/runjump`).
- `lean/Rules.lean`: `round`, `zig`, `cR1`, `cR2`, `dL`, generated by `py/gen_rules.py` (`bbtools.symtm`).
- `c/tok.c`: prints the tape at events (here: state A at the left end), tokenized into the words b and c.

## Status

Open. Lean: `step_none_iff`, no halt in 10,000 steps by the kernel and in 10^7 by `native_decide` (`lean/Blank.lean`),
and the rules above (`lean/Rules.lean`, kernel). C (`tools/c/triage.c`): no halt in 10^9 steps.

## Pages

- [`pages/holdouts/1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/explainer.html`](../../pages/holdouts/1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/explainer.html)
- [`pages/holdouts/1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/proof-status.html`](../../pages/holdouts/1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/lean/check.sh
PYTHONPATH=tools/py python3 holdouts/1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/py/gen_rules.py
gcc -O2 -o tok holdouts/1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/c/tok.c && ./tok 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB 100000000 at A L b=1111110,c=111110 1000000
```

## Accelerated run

Trusted computation: `tools/c/rleaccel.cpp` (compiled port of `tools/py/bbtools/rleaccel.py`, checked against it by
`tools/tests/test_rleaccel_cpp.py`), blocks of 6, runs from blank tape without a halt to 1.32·10^11 machine steps (exact; tape:
485,514 cells). It ran about 30 minutes, resumed from a checkpoint after interruptions, so its macro count
(22,070,000,000) differs from an uninterrupted run's. Command: `g++ -O2 -o rleaccel tools/c/rleaccel.cpp && timeout 1800 ./rleaccel 1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB 6 1000000000000000 run.ck 300`.

## Where it can halt (24 December 2026)

`lean/Untouched.lean` (kernel, written by `tools/haltside/lean_cert.py`): `halt_untouched`, if the run from blank tape halts, the
head is then on a cell it has never visited, with untouched tape all the way to the left. How often the head reaches that end is in
[HALT_SIDE.md](../HALT_SIDE.md).
