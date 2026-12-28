# The left end settles into one short list of shapes (25 December 2026)

This machine Z, `1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE` (X) and `1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE` (Y) are one table started in
three states. A halt can only happen at the left end (`../lean/LeftEnd.lean`). States below are X's; Z starts in X's state E.
Everything here is trusted computation, nothing is proved, and **all three machines stay open**.

A *left extension* is a moment when the head reaches a new leftmost cell. Its *shape* is the state and the first n cells from there.

## What was found

* **One list for all.** The runs of X, Y and Z to 10^10 steps (51,143, 51,130 and 48,483 left extensions) show exactly the same shapes: 12, 26, 54, 112, 223 for
  n = 8, 12, 16, 20, 24. Z reached all 223 by step 3.1·10^9, X only at 7.6·10^9.
* **Any tape falls into it.** Take a real shape of 8 cells and fill 2,000 cells to its right with random bits. From the 30th left extension on, the first 24 cells were always one
  of the same 223 shapes: 0 exceptions in 21 million extensions. All 223 occur. So the list belongs to the table, not to the start (`shapes.cpp`).
* **The list is thin.** In random tapes at extension 200 to 400 the number of prefixes of 28, 32, 36, 40, 44 cells seen is 452, 923, 1,904, 3,790, 7,471 (6.2 million samples, the last ones not quite complete): it doubles about every 4 cells.
* **Dangerous tapes are rare and die early.** Of all right parts to depth 33 behind the 12 real 8-cell shapes (4·10^8 tapes, `alltapes.cpp`), 44 halt, all after 2, 3 or 4 left extensions, all with
  `0000` in the tape. All of them begin with shapes that are not in the list: no shape seen agrees with one for more than 10 cells. Random right parts
  halted 7 times in 2.5 million trials, also after 2 to 4 extensions.
* **24 real cells were enough protection.** Behind the 223 real shapes, every right part to depth 39 was tried: no halt, and the first 12 cells never left the list of 26.
* **Backward tree.** Running back from the halt with all tapes that use at most D cells gives a finite tree: at most 5 left extensions before the halt for D = 16 to 32, at most 8 for D = 36 (9.3·10^8 nodes, `backtree.cpp`).
* **The right end is the same cycle for all three.** Extensions to the right repeat with period 16 (state and last 30 cells, from the 24th extension at the latest, over 17,000 extensions), with the same 16 forms in the same order.
* **The left end locks for long stretches.** For about 42% (Z) and 54% (X, Y) of the first 10^10 steps the left extensions repeat exactly (state and 60 cells) with period 18, 13 or 8, up to 6,000 in a row,
  rarely with 38, 54 or 57. Each stretch seen so far ended.

## How often a settled left end halts (26 December 2026)

`./shapes random SEED 240` for seeds 11 to 14 (4 minutes each): 178,840,704 left extensions from the 30th to the 150th, behind
random right parts of 2,000 cells. Exactly 4 runs halted, all at the 4th extension; none halted at any later extension.
Every shape of 24 cells was again one of the 223. So once the left end is in the list, the chance of a halt at an extension
is below 2·10^-8 (no case in 1.8·10^8, 95% bound), measured on random right parts, not real ones. The real runs are tens of
thousands of extensions past that point, so in this model none of the three machines halts. This is a heuristic: real right
parts are not random, and a small grammar for the list would be needed to make it a proof.

## The tape is two words, with few exceptions (28 December 2026)

Counted, not proved (`words.cpp`, runs of X, Y and Z to 5·10^9 steps, looked at when a new outermost cell is reached and the step count has grown eightfold).

* **At a new leftmost cell** the tape reads as a sequence of the two words `01010` and `11111110`, in an order with no visible period. What fits neither word is 2 to 2.5% of the
  cells at 8·10^6 steps and 0.3 to 0.8% at 4·10^9 (332, 327 and 806 of about 10^5 cells). The exceptions are few kinds, mostly `111110` and `010111110`.
* **At a new rightmost cell** the same tape reads as `10` and `110`, with 0.0 to 0.1% of the cells left over from 5·10^8 steps on.
* So the thin list of left ends has a plain reason: the first cells are a few words from an alphabet of two.

**Whole words do not give a closed set yet.** `wordclosure.cpp` sums up each side of the head by its nearest cells and lets a star stand for all complete words beyond them.

* The runs need little: 5,046 situations for all three starts together in 2.4·10^8 steps each, up from 4,816 in 6·10^7 (still growing slowly).
* The smallest closed set is far larger. With 2 words kept on the left it reaches a halt after 15,507 situations; with 4 words, 20 cells on the left and 12 on the right it reaches one after
  19,585,223. With 24 cells on each side it passed 3·10^7 situations with neither a halt nor an end.
* What is lost is which pasts go together: when the head walks back into a star, the set allows every tape that ever led to that star.

## Three shorter ways that do not work (28 December 2026)

Trusted computation, nothing proved.

* **The list is not closed for free right parts** (`nextshape.cpp`). Put any cells behind a listed shape of 24 cells and run to the next left extension, reading at most 36 cells: of 15,816 finished cases 2,227 give a
  shape that is not in the list. (No halt; 110,029 cases go deeper.) So the list holds in the runs because the right part has already been worked over many times, not because of the 24 cells. A left-end argument
  that lets the right part be anything cannot work with this list.
* **Wider windows do not help** (`windows.cpp`). Take the situations of the runs, N cells on each side of the head, and let the farthest new cell be any that a seen side of N cells allows. About a
  quarter of the neighbours got this way never occur in the runs: 27, 26, 24, 24, 24, 25 and 27% for N = 8, 12, 16, 20, 24, 32 and 40. For N = 8 and 12 this is the same after 8 times as many steps, so
  it is not a lack of data there. The two sides of the head know about each other over more than 40 cells.
* **There is no short list of restarts** (`afterdeep.cpp`). Most left extensions change only the first cells, like a counter, and the tape behind stands still. But after an excursion of 2n cells or more the first n cells
  are not one of a few forms: for n = 128 there were 2,671 forms in 4·10^9 steps and 4,165 in 1.6·10^10 (machine X), still growing. So the left end is not a counter with a fixed set of resets.

## Why this is not a proof yet

The natural proof is a finite list of shapes that is closed whatever the right part does.

* What an *arbitrary* right part can do is a list of signals (state in which the head leaves, state in which it comes back). Any two consecutive ones form one of 178 pairs (`signals.py`).
* Against that rule no single step from a real shape halts, and the list closes at a finite size: 200, 971, 4,794, 23,756, 117,911, 392,886 shapes for n = 12, 16, 20, 24, 28, 31 (`closure.cpp`).
  But about one shape in ten then halts, the first ones two extensions away, through state C with `01011111`. The rule for three consecutive signals gives the same lists.
* So the size of the window does not help: the proof needs a condition on the right part that rules out the finely tuned signals, and real right parts satisfy one (they come from the same list).
* Exact windows on both sides of the head (n-gram closure) reach a halt for 8, 12, 16, 20 and 24 cells per side; 28 per side had not finished at 7.4·10^8 configurations.

**Next step.** Use the two words as the condition on the right part, and split the star of `wordclosure.cpp` by what the 5,046 real situations tell apart.

## Run it

    g++ -O2 -o shapes shapes.cpp; ./shapes real E 3.2e9 > a; ./shapes random 9 40 > b; cmp a b     # same 223 shapes
    ./shapes random 9 25 > s24; g++ -O2 -fopenmp -o nextshape nextshape.cpp; ./nextshape s24 36 24
    g++ -O2 -o windows windows.cpp; ./windows 12 8e8; g++ -O2 -o afterdeep afterdeep.cpp; ./afterdeep 1.6e10 A     # 2 minutes
    g++ -O2 -o words words.cpp; ./words 5e9 0
    g++ -O2 -o wordclosure wordclosure.cpp; ./wordclosure real 60 4 60 1 2.4e8; ./wordclosure closure 60 2 60 1 1e7; ./wordclosure closure 20 4 12 1 3e7
    g++ -O2 -o alltapes alltapes.cpp; ./alltapes 31 3
    g++ -O2 -o backtree backtree.cpp; ./backtree 32 60
    python3 signals.py 4 2 > aut; g++ -O2 -o closure closure.cpp; ./closure aut 16 16 0 a
