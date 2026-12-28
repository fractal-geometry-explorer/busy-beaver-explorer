# 1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE

bbchallenge id 161169. One of the six-state holdouts whose halting from blank tape is open (group G10, family F10).
Family: **two-block bouncer whose exchange is a binary halving cascade, with self-similar restarts**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RD |
| B | 0RC | 0RD |
| C | 0LD | 1LE |
| D | 1LC | 0RB |
| E | 1LF | --- |
| F | 1LA | 0LE |

## What it does

Each time the head steps onto a new cell at the right end in state C (an *event*) the tape is almost always
`(10)^x 0^y`, written (x, y), and the width 2x + y has grown by 4 or more since the last event (by 4 + 2r, see the
closed form below). Between two events the head
makes one *pass*: a sweep left, then a sweep right.

**The sweep left** turns the 0 block into pairs: `(10)^x 0^y` becomes `(10)^(x-2) 11 (10)^(y/2+1)` with a separator
`11` (Lean: `sweep_left`).

**The sweep right is a front** that halves every block of pairs it meets. The front is
`(10)^a 0^z [head] (10)^b`: one *cycle* eats two pairs ahead and puts one pair and two 0s behind
(a, z, b) -> (a + 1, z + 2, b - 2), in 28m + 30 steps where z = 2m (Lean: `cycle`, `front_cycle`; `front_cycles`
iterates it k times by induction). Inside a cycle the word `0 1 1 1 0` walks left through the 0s, turning each into
a 1, 13 steps a cell (`fill`), and the 1s are turned back into 0s on the way right. So the front leaves behind half
as many pairs as it ate, plus a block of 0s.

What happens at the end of a block depends only on the parity of b there:

| where the block ends | b odd | b even |
|---|---|---|
| at the separator `11` | **reset**: the 0s behind the front are turned back into pairs and become the block ahead, b = (z + 3)/2, z = -1, a + 1; the block after the separator loses one pair | **cross**: a + 1, z + 4, the front goes on into the block after the separator |
| at the right end | the pass ends: (x', y') = (a + 1, z + 5) | **reset** as on the left, b = (z + 3)/2, z = -1 |

A reset re-reads the 0s as a new, half-size block, so the front can reset several times in a row: on the left
block the counts run b -> (b + 1)/2 while b stays odd (b - 1 is halved each time), on the right block
b -> (b + 2)/2 while b stays even (b - 2 is halved each time). The number of resets is a 2-adic valuation, which is
where the irregular jumps of x come from. The pass starts with the front (2, 1, x - 5) on the left block and
c = y/2 + 1 pairs in the right block.

## The pass map

Put together (`py/passmap.py`, `step`):

```
a, z, b, c = 2, 1, x - 5, y/2 + 1
while b odd:  a += (b-1)/2 + 1;  z += b - 1;  b = (z+3)/2;  z = -1;  c -= 1      # resets on the left block
a += b/2 + 1;  z += b + 4;  b = c - 2                                               # cross the separator
if b < -2: restart (below);  if b in {-2, -1}: (a, z, b) = (a-1, z-2, b+2)          # the same front
while b even: a += b/2;  z += b;  b = (z+3)/2;  z = -1                              # resets at the right end
a += (b-1)/2;  z += b - 1;  (x', y') = (a + 1, z + 5)
```

It agrees with the machine on all 1,396 events from blank tape up to 2·10^10 steps, and on 300 random starts
(x ≤ 400, y ≤ 80) (`python3 py/passmap.py check-blank 800`, `check-random 300`).

## Restarts

When the left block resets more times than the right block has pairs (c < 0 at the crossing, j = -c), the pass
ends differently: the next event is `(10)^X 0^Y0 10 0000` with

    Y0 = 2^j (z - 4) + 1,   X = a - ((2^j - 1)(z - 4) + 2j + 1)/2

(checked on all 542 such starts with x < 1,100, y < 16). `10 0000` is the tape of the run from blank after 13 steps.
What follows is **a copy of the run from blank tape**, played to the right of a wall of X pairs: its events are
exactly the blank run's, while the buffer of 0s between the wall and the copy shrinks by 3 a pass (the copy's left
end creeps 3 cells left each pass). When the buffer runs out, everything depends on Y0 mod 3:

- **Y0 = 0 mod 3**: after k = Y0/3 passes the buffer is 3 and the copy merges into the wall: the next event is
  (X + x, y) where (x, y) is the blank run's (k+1)-th event.
- **Y0 = 2 mod 3**: the buffer reaches 2 and **the machine halts** two passes later.
- **Y0 = 1 mod 3**: the buffer reaches 1 and the wall itself is cut down (to about half, or 3/4) with a new buffer;
  this nested case is decoded below (block rules, Z = 1).

(`python3 py/passmap.py check-restarts 40` compares the first two cases with the simulator.) So the halting
question is: **does the run ever reach a restart whose buffer is 2 mod 3?** Example halting tapes:
(10)^(2^m+4) 0^(2m-6) halts for every m checked (3 to 9: `py/passmap.py halts 9`); its restart has buffer 5.

## The run from blank, by the model

`c/model.c` iterates the pass map with the restart rules. The first restart is at the 975,986th event,
x = 2,497,092, y = 6 (about 7·10^18 steps): j = 2, wall 2,419,060, buffer 156,069 = 0 mod 3, so it merges after
52,023 passes of the inner copy, giving (2,485,572, 133,026). After that there is no further restart through
4.29·10^10 passes (width 2.2·10^11, roughly 10^32 to 10^33 steps at 0.8 to 1.1 W^2 steps a pass; 15 minutes). This is a model, not a proof: every
rule in it is checked against the simulator on many cases, but only the cycle, the fill and the left sweep are
proved in Lean.

Restarts are rare (y has to be tiny when the left block has many resets in a row), and a restart halts only if its
buffer is 2 mod 3. Whether one ever comes is a question about how often y is small at the same time as x - 5 has a
long run of the right binary digits.

## It is predicted to halt (26 December 2026)

**An unconfirmed prediction, not a proof: the machine halts from blank tape after about 6·10^54 steps.** Write N = x + y/2 - 2 and
q = y/2 for an event (x, y). The run reaches the event N = 2,270,368,501,379,637,189, q = 3
(x = 2,270,368,501,379,637,188, y = 6), restarts there with a buffer that is 2 mod 3, and halts.

**One pass in closed form** (Lean, kernel, every size: `pass` in `lean/Pass.lean`). With p = x - 4 = 2^j u (u odd):

- if j > q + 1 the pass ends in a restart;
- otherwise put T = u + q + 2 - j = 2^r w (w odd). The next event has q' = (w + 5)/2 and N' = N + 2 + r.

So the half-width grows by 2 plus a power-of-two valuation, about 2.56 a pass on average.

**Runs merge.** When p is odd, T = N: the next event depends on N alone and the run forgets x. Runs from different
starts therefore fall together, usually within about 50 cells of growth. So whether the run reaches a given far event can
be tested by starting a little before it.

**Restarts can be listed by algebra.** A restart needs a small q, so the T before it is 2^r w with w small. Along a chain of
passes since the last odd p, T is a fixed fraction of the N at the start of the chain, so each chain and each (r, w)
gives at most one N. `c/restarts.c` goes through all chains of up to 38 bits (786 million; 10^11 divisions) and finds
three restarts on the merged run up to there:

| N | q | j | buffer | mod 3 | what happens |
|---|---|---|---|---|---|
| 2,497,093 | 3 | 6 | 156,069 | 0 | merges, the run goes on (seen directly) |
| 164,917,633,293,320 | 6 | 10 | 1,288,419,010,105 | 1 | the front takes the wall again; new wall 82,136,711,894,135, new buffer 164,273,423,788,269 = 0 mod 3; merges near N = 2.24·10^14 |
| 2,270,368,501,379,637,189 | 3 | 6 | 141,898,031,336,227,325 | 2 | **halts** |

What supports it:

- `py/blocks.py merge`: 4,998 of 5,000 random starts 1,000 to 4,000 cells before each of the two far restarts reach it.
- `c/windows.c`, a separate search that runs the map near each possible place, lists the same 24 events with q <= 9 between 2^24 and
  2^34 as following the map all the way, and finds the same three restarts.
- 730 restarts with q = 3, j = 6 and smaller u: every one with u = 1 mod 3 (buffer 2 mod 3) halts.

What is missing for a proof:

- That the real run has merged before each of these events. Nothing yet excludes a long chain of even p.
- That no other restart lies on the way. Chains over 38 bits are not searched. A missed restart would matter only if it halts
  (then the machine halts anyway), or carries the run past the last event (it would have to lie shortly before it), or runs off for ever.
- That the last restart halts, as a theorem: the copy of the run inside the buffer has to be replayed.

## Block rules: every restart decoded (26 December 2026)

Between events the tape is a list of walls with buffers, `(10)^X 0^Z`, then a front `(10)^a 0^z D>` and blocks of pairs
separated by runs of ones. `py/blocks.py` (`step`) has the rules. The ones that settle the restarts:

- **A restart** is a front with one pair left before anything but a separator `11` with pairs behind it. It leaves its
  a pairs as a wall with a buffer of z - 1 zeros, and a new copy of the run starts behind them.
- **Each sweep back takes 3 zeros** from the nearest buffer Z.
- **Z = 3**: the buffer is used up and the front goes on right after the wall (the merge).
- **Z = 1**: the sweep goes on over the wall, and the front takes the wall's pairs again as its first block. This is the case that was
  not decoded before. It usually makes a new wall and a new buffer.
- **Z = 2**: the sweep takes one zero too many and leaves the wall as `(10)^(X-1) 1`, a buffer of -1. The run goes on, and
  **the next sweep that meets this wall halts**. That is the only way the machine halts, up to a few tiny tapes.

Two patterns run for ever, so the table itself can also escape a halt: `1 0 D> 1 1 0 1 (10)^c ...` on blank tape moves left,
and a last block of 4 pairs met by a front without zeros moves right. Both need tiny tapes, and the run from blank meets
neither in the part followed.

Checks: `blocks.py rules` (1,499 of 1,500 random tapes agree, the other is a tiny tape the rules leave out),
`blocks.py runs` (1,500 whole runs of up to 12 passes agree, 673 of them halt), `blocks.py form` (100,000 random events).

## The last restart halts (26 December 2026, Lean kernel)

`lean/Halt.lean`, `lean/Thirds.lean`, `lean/ThirdsCert.lean` (written by `py/thirds_cert.py`):

- Events are written (x, q) here, as in `lean/Pass.lean` (q = y/2). From the event (11, 3) the run enters the cells left of everything it has visited only in state E, and then takes
  three of them: `1 1 1` in states E, F, A, and back. A closed set of 7,466 situations (6 cells left, 5 right) proves it.
- A restart at (x, q) with x - 4 = 2^(q+1)·2h leaves the wall, 2h + 2 zeros, and the event (1, 2), where the run from blank
  tape is after 13 steps (`restart_to`). So the run starts again in front of the wall.
- The copy cannot tell the wall from free tape until it wants new cells for the (m+1)-st time, if 2h + 2 = 15 + 3m. Then
  it reads the wall's last 1 in state E, the halting transition (`copy_halts`, `restart_halts`).
- `last_restart_halts`: if the run from (11, 3) reaches the event x = 2270368501379637188, q = 3 (y = 6) having taken more than
  47,299,343,778,742,437 groups of three new cells, the machine halts. The hypothesis is stated for every tape beyond the
  cells the run uses, so it is about the run alone.

What is not proved is that hypothesis: that the run gets there (with no restart on the way that carries it past).

## Can the passes be skipped? (27 December 2026)

Short answer: not with any method found so far, but the prediction is local, and a full check of it would cost about
4·10^14 cheap steps instead of 9·10^17 passes.

**Following the run.** About 9·10^17 passes at 1.2·10^8 a second: about 240 core-years.

**Entry states.** After a pass with odd p the state depends on N alone, so the run near a point X is fixed once it is known
which pass first reaches N >= X. `c/window.c` follows the chain of even passes from every odd pass at N0 in [X - Y, X),
collects the different states that first reach N >= X, and runs them all forward. At the halting event
(N = 2,270,368,501,379,637,189, q = 3) with X 10^5, 10^7 and 10^9 below it (Y = 2,000 to 20,000) there are 6 entry states
each time. They all fall together within 100 of X and reach the halting event with q = 3. The same program reproduces the two
earlier restarts (N = 2,497,093 and 164,917,633,293,320). So the halt follows from two statements about the whole run, and
from nothing else: (1) no chain of even passes after an odd pass jumps over a window of 2,000 (that needs about 1,000 even
passes in a row; the longest seen in 10^9 passes is 30), and (2) no restart below the window carries the run past it.

**Why the usual shortcuts fail.** A chain of even passes after an odd pass at N is fixed by the low bits of N.
`c/tree.c` splits N by its bits until every chain is fixed: the number of open cases grows by a factor of 1.70 for each bit
(measured from 19 to 34 bits; 7.2·10^7 open at 34 bits). Over the 61 bits of N up to the halting event, that is about
1.3·10^14 open cases and 4·10^14 steps of the tree (35 ns each now, so about 150 core-days). This tree would prove
statement (1) and list every possible restart for statement (2), which `c/window.c` could then settle one by one. Block
jumps (the passes in a block of 2^K values of N depend on the block only through rare long chains) gain at most about 100
times, as found on 26 December. The real part of the map contracts (that is why runs merge) but the 2-adic part expands
by the same factor, so there is no closed form for many passes.

## Status

**Open, predicted to halt.** Lean (`lean/check.sh`): `Halt.lean`: `last_restart_halts`, the last restart halts if the run reaches it (kernel); `Pass.lean`: `pass`, one whole pass in closed form for every size
(kernel); `Orbit.lean`: `first_restart`, from blank tape the machine reaches the event (2497092, 6) after 975,980
passes, where the map stops (`native_decide`); the halting configurations, no halt in 10^4 steps (kernel) and 10^7 steps
(`native_decide`); `Rules.lean`: `fill`, `cycle`, `sweep_left` (generated by `lean/rules.py` with
`tools/py/bbtools/symtm.py`); `Front.lean`: `front_cycle` and `front_cycles` (k cycles, by induction). Deciders tried
without success before: `bbtools.ctl` (K = 2..6), `ngramcps` (widths 2..6, `-H 2`, `-H 3`, `-U`).

## For later

- ~~Prove the last restart~~: done, `lean/Halt.lean` (see "The last restart halts").
- Prove that the run reaches the event x = 2270368501379637188, q = 3 (y = 6). Followed pass by pass it takes about 9·10^17 passes
  (the map runs at 1.2·10^8 passes a second on one core, so decades of CPU); a proof needs a way to skip.
  Tried (26 December 2026): block jumps. Write N = c·2^K + n; from a pass with odd p the next passes are the same functions
  of n for every c until a 2-adic valuation depends on c. One path through a block, with bitmaps of its passes, then
  lets the run jump to the next such pass (checked exactly against the plain map). But these passes come from chains of
  even p and thin out only like 2^(-K/4): 3.4% of passes at K = 16, 0.5% at K = 28. With the memory for K = 34 that is
  about a 100-fold gain, still 10^15 passes or more. A way around the chains would be needed.
- Exclude long chains of even p near the last event (or bound them), so that the merge is a theorem.
- Exclude restarts that carry the run past the last event.

## Reproduce

```sh
gcc -O2 -o c/events c/events.c && python3 py/passmap.py check-blank 800 && python3 py/passmap.py check-random 300
python3 py/passmap.py check-restarts 40 && python3 py/passmap.py halts 9
gcc -O2 -o model c/model.c && ./model 100000000000
gcc -O2 -o c/blocks c/blocks.c && python3 py/blocks.py rules 1 1500 && python3 py/blocks.py runs 1 1500
python3 py/blocks.py form 100000 && python3 py/blocks.py merge 1 5000
gcc -O2 -o c/restarts c/restarts.c && c/restarts 100 2270368501379637400 24 0 1    # a second; 38 bits: about 80 minutes of CPU
. /etc/profile.d/lean.sh && lean/check.sh
```

## Pages

- [`pages/holdouts/1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE/explainer.html`](../../pages/holdouts/1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE/explainer.html)
- [`pages/holdouts/1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE/proof-status.html`](../../pages/holdouts/1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE/proof-status.html)

## Accelerated run

Trusted computation: `tools/c/rleaccel.cpp` (compiled port of `tools/py/bbtools/rleaccel.py`, checked against it by
`tools/tests/test_rleaccel_cpp.py`), blocks of 2, runs from blank tape without a halt to 8.52·10^13 machine steps (exact; tape:
115,942 cells). It ran about 30 minutes, resumed from a checkpoint after interruptions, so its macro count
(15,750,000,000) differs from an uninterrupted run's. Command: `g++ -O2 -o rleaccel tools/c/rleaccel.cpp && timeout 1800 ./rleaccel 1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE 2 1000000000000000 run.ck 300`.
