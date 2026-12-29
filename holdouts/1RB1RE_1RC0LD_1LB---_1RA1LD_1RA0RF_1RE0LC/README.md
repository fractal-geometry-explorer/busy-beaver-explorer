# 1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a Coq proof. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 151599. One of the six-state holdouts (group G07). It never halts (28 December 2026, Coq).
Family: **two-symbol-pair rewriting system (three states D, E, B on bits) driven by a zig-zag over a block**.
Decision: **never halts** (Coq, `coq/Repeat151599.v`, no axioms; the repeat was found by BGGBacioiuC).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RE |
| B | 1RC | 0LD |
| C | 1LB | --- |
| D | 1RA | 1LD |
| E | 1RA | 0RF |
| F | 1RE | 0LC |

## It never halts: the end of the region repeats (28 December 2026)

BGGBacioiuC found ([bb6-151599-returns](https://github.com/BGGBacioiuC/bb6-151599-returns)) that the rounds become
periodic. From about round 9,990,000 on, the end of the region comes back every **13,969,659 rounds**, with
**4,066,556 more block words** each time. One period reads only a few hundred pairs into the region it starts with, so
it runs again in the same way, for ever, and the block never runs out.

- **Coq** ([`coq/`](coq/README.md)): `nonhalt : ~ halts tm c0` on busycoq's definitions, no axioms, the long
  computations included. 19 minutes.
- **Our own round program** (`region/cycle.c`, trusted, written before from other rules) finds the same period and the
  same gain: from round 10,001,000 the last 12,285 pairs agree one period later and the period reads 906 pairs deep.
- Their two C programs give their published output here, and their Lean theorem (the induction, with the two
  computations as hypotheses) compiles and passes leanchecker.

**What this file had wrong.** The sections below call the open condition "the shape of the probabilistic cryptids ...
with no known method of proof". They miss a simple argument. A round reads only near the end of the region, and the
region grows. So there are moments after which nothing below the last few hundred pairs is ever read again. Everything
after such a moment is fixed by those few pairs, and when the same pairs come back at a later such moment the run
repeats. Such moments kept coming here (in 10 million rounds the visible end was at its shortest 129 pairs), so a
repeat was to be expected, only after a long time. The same search can be made for any machine whose rounds read
only near the end of a growing word, with the rest of the state being counters that only have to stay large enough.

```sh
cd holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC
gcc -O2 -o /tmp/psim c/psim.c && /tmp/psim 1000 1 /tmp/L1e3.txt > /dev/null
gcc -O2 -o /tmp/cycle region/cycle.c && /tmp/cycle /tmp/L1e3.txt 10000000 13969659     # 90 seconds
sh coq/build.sh /path/to/busycoq                                                        # 19 minutes
```

The rest of this file was written while the question was open.

## What it does

**Read the tape two cells at a time.** Write `0 = 01`, `1 = 11`, `a = 10`, `b = 00` (b is also the blank pair), and
put the head either before a pair (`X>`: state X on its first cell) or after one (`<X`: state X on the second cell
of the pair to its left). From either position the machine leaves the pair after at most 3 steps, so it is a machine
on pairs (`py/pairs.py table`; every macro move is a Lean theorem for every tape, `lean/Pairs.lean`). After the
start-up (the last other move is in round 387) only twelve of the 48 moves are ever used, and these are the whole
machine from then on:

    1 <D  ->  <D 1          0 <D  ->  1 E>
    E> a  ->  0 E>          E> 0  ->  1 E>          E> 1  ->  <B a          E> b  ->  1 B>
    1 <B  ->  <D a          0 <B  ->  1 B>
    B> 1  ->  <D 0          B> a  ->  <D b          B> b  ->  <D 0          B> 0  ->  HALT

Left of the head there are only bits (0, 1); the symbols a and b live only right of the head. Composing the B moves:

    D moving left:   1 <D -> <D 1        0 <D -> 1 E>          (D looks for a 0, sets it, and E starts to the right)
    E moving right:  E> a -> 0 E>        E> 0 -> 1 E>          (E raises every symbol by one: a -> 0 -> 1)
                     1 E> 1 -> <D a a    0 E> 1 -> <D 1 b      (a 1 sends it back, and what it leaves depends on the bit behind)
                     E> b 1 -> <D 1 0    E> b b -> <D 1 0      E> b a -> <D 1 b
                     E> b 0 -> HALT

So **the machine halts iff E ever reads `b 0`**.

**A round.** At the end of a round the tape is `R (0011)^k E>` with blank to the right: a word of bits R (the
*region*) and the block, k copies of `0011` (the 8-cell word 01011111). Then

    E> b b  ->  <D 1 0                                             (2 new pairs at the right end)
    (0011)^k <D  ->  <D (1aab)^k              38 steps a word       (Lean: `sweep_left`)
    ... the head works at the end of R, a real computation in the D/E system above ...
    001 B> (1aab)^n  ->  (1001)^n 001 B>      26 steps a word       (Lean: `sweep_right`)

and E reaches the blank again. Each round adds 4 cells: on average the block gains 0.291 words and R 0.835 pairs.
R is not a counter with digits: it is the trace of the D/E system and looks random, but it is not arbitrary (in
8·10^5 pairs of R after 10^6 rounds the words `100010` and `101010` never occur, nor `0000000`; only 118 of the
128 words of 7 bits occur and 223 of the 256 of 8 bits).

**The work in R is local.** `c/psim.c` runs the pair machine with the two block rules as jumps (exact; step counts
equal to the plain pair machine, which equals the plain machine round by round, `py/pairs.py check`). In 3·10^7
rounds (8,388,105,420,665,431 steps, k = 8,734,830, R = 25,061,030 pairs) there is no halt, and the number of pairs of
R read in a round has a geometric tail:

| pairs of R read in a round | < 8 | < 16 | < 32 | < 64 | < 128 | < 256 | < 512 | < 1024 | < 2048 | < 4096 |
|---|---|---|---|---|---|---|---|---|---|---|
| rounds | 1,984,851 | 6,224,610 | 8,286,816 | 6,165,124 | 4,064,858 | 2,218,468 | 886,379 | 163,503 | 5,382 | 7 |

The deepest round read 2,731 pairs, while R grows by 0.835 pairs a round: the left half of R is never read again
(between rounds 8,388,608 and 16,777,216 the lowest pair read is number 6,998,950 of 14 million). The earlier
estimate of a heavy tail (first pass, from cells that *differ* between visits) was wrong: the depth is about
1,500 pair moves a round on average, independent of the round.

**Evidence for an invariant.** A halt needs `b 0` right of the head. Following the moves back, the first step to it
is E reading a 1 that is followed by `0` or `b` *with a 0 behind it* (`0 E> 1 0` gives `<D 1 b 0`, then `<D a a b 0`, and the next time E
comes through `a a` it reads `b 0`). Counted over the 3·10^7 rounds:

| E reads 1, next symbol is | 0 | 1 | a | b |
|---|---|---|---|---|
| bit behind E is 0 | **3** (rounds ≤ 7) | 680,762,334 | 558,856,010 | **0** |
| bit behind E is 1 | 950,895,256 | 1,334,853,230 | 972,641,756 | 2,248,774,623 |

and `E> b` was followed by `0` never, by `1` 627,111,079 times, by `a` 1,009,156,276 times and by `b` 353,784,173
times. A dangerous situation that arose with a fixed probability would have been seen billions of times; it has
not occurred once after round 7. So the configurations of the D/E system reached from blank tape satisfy a
structural constraint that excludes the halt, and the machine very probably never halts; the constraint is not
known. It is not a local one: n-gram closed position sets on the pair machine (windows of up to 9 pairs on each
side, seeded with the steady-state words) and the direct finite-automaton closure with "last n pairs" automata
(n ≤ 5) all let the halt in; so do n-gram closed sets over run-length coded tapes (windows of up to 7 maximal
runs a side, counts capped at 2 to 12), which can express "any number of a's", from blank tape and from the tape of
round 398. One reason is plain: every such closure also contains the configurations with the head deep in the old
part of the region or at the left end of the tape, where the start-up left other words; that the head stays out of
there is, so far, only a statistical fact.

## Status

Decided: it never halts (first section). What follows is the state before that.

- **Kernel:** `step_none_iff`, `blank_runs_kernel` (`lean/Blank.lean`); `sweep_left`, `sweep_right`
  (`lean/Rules.lean`, from `py/rules.py`); the 41 macro moves of the pair machine for every tape (`lean/Pairs.lean`,
  from `py/pairs.py lean`). **native_decide:** `blank_runs_native` (10^7 steps).
- **Trusted:** the pair machine equals the plain machine at every round, tapes and step counts (`py/pairs.py check`,
  398 rounds, 3·10^6 steps); `c/psim.c` with and without the block jumps gives the same step counts; no halt in
  3·10^7 rounds = 8,388,105,420,665,431 steps; the last macro move outside the twelve of the D/E/B system is in
  round 387; the tables above.
- **Proved in Lean (kernel), `lean/RoundMain.lean`:** no round that starts with a block of k >= 3 words can halt before
  it ends, whatever bits the region holds, unless the head reaches the left end of the region (`round_halts`; the
  invariant holds after the leftward sweep for every k >= 1, `after_sweep`). The certificate in `lean/RoundCert.lean`
  (generated by `region/gen_round_lean.py`) says that right of the head the tape is always a string of `1`, `aa`,
  `aab` ending in `aab 1 0`. See [`region/README.md`](region/README.md).
- **Trusted (computed, `region/blockloss.py`):** for every region, a round started with k >= 2 words ends with
  k' >= k - 1.
- **Heuristic:** it never halts (the precursor of the halt does not occur in 3.2·10^9 opportunities).
- **Proved in Lean (kernel), `lean/LeftEnd.lean`, 26 December:** the machine halts from blank tape only if the block
  runs out (`halts_block_empty`). See the section below.
- **Open:** the one condition left: the block never runs out. (Until 26 December there was a second one, that no round
  reads back to the left end of the region; it is no longer needed.)
  A second try (23 Dec) found no monotone quantity for either. For the block the missing statement is now about the
  round map alone: no region found, by exhaustive and adversarial search, makes the block fall more than 4 words
  (trusted searches, not a proof; in 3·10^7 rounds the fall is 4 on 68 occasions and never 5). See the last section of
  [`region/README.md`](region/README.md).

## The machine halts only if the block runs out (26 December 2026)

**Theorem** (`halts_block_empty`, `lean/LeftEnd.lean`, kernel, no hypothesis). If the machine halts from blank tape,
then after step 3,313 there is the end of a round at which the tape does not end in the block word `0011`.

The round lemma allowed one other way out, the head coming within 8 cells of the left end of the region. That way is
now closed. From step 61 on the tape begins with the pairs `111`, and only two things can happen when the head walks
onto the last pair of a left side `1111` (blank further left):

    1111 <D  ->  11100001 B>   (115 steps)            1111 <B  ->  111000 E>   (49 steps)

Again the tape begins with `111`. A left side made of bits only, of any length, can give the same two answers, so the
automaton of `lean/RoundCert.lean` already covers them (`cov_D`, `cov_B`). Nothing has to be known about how deep a
round reads.

**Answers to visits.** Why this works: cut the tape left of the head between two pairs. The left part is entered only
in state D or B and sends the head back only in state E or B, so all that matters of it is its list of answers. One
more pair in front of the cut turns a list of visits into another list, by a rule with finitely many cases. The lists
of answers of all left sides, of every length, lie in a set given by the last 4 visits (135 histories, an automaton
with 13 states), and no halt occurs in it (`region/falls.py answers`, trusted; 3 visits are not enough).

**The plan for the block fails.** On 23 December the open fact was reduced to a statement for every region: the block
never falls more than 4 words. It is false. Building a tape pair by pair for a wanted list of answers gives

- a region of 63 pairs on which a block of 20 words goes 20, 19, 18, 17, 16, 17, ... (four losses in a row, a pattern
  that the notes list as never occurring);
- a region of 184 pairs with 20, 19, 18, 17, 16, 15, 16, ... (five in a row).

Both are run on the machine itself (`region/falls.py check`). With 4 words in the block the second region makes the
machine halt after 62,635 steps, also with `111` put in front of it (`fall_halts`, `lean/FallTape.lean`, kernel). So
bits, `111` at the left and a block of 4 words do not keep the machine from halting. A search for a fall of 6 found none
(32 million cases, and a second run stopped after 28 minutes); whether falls have a limit is not known. A proof has to
use what the run itself writes into the region, not a statement about all regions.

```sh
cd holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/region
python3 falls.py check && python3 falls.py left && python3 falls.py answers           # 3 s
python3 falls.py targets 5 30 > /tmp/t5.txt                                           # 30 s
g++ -O2 -std=c++17 -o /tmp/fallsearch fallsearch.cpp
/tmp/fallsearch 25000000 200 6 0.1 < /tmp/t5.txt                                      # a fall of 5: minutes, 6 GB
```

## Falls on tape the machine has written itself (27 December 2026)

The tapes of the section above were built by hand, and the machine could not have written them: run backwards, the
region of 184 pairs has no earlier round at all, and the one of 63 pairs has only one. So the question was whether tape
written by the machine is better. It is, but only by a factor.

**What the machine writes.** Every new pair starts as a 1 and is changed only by visits, so a region is a row of 1s
after some list of visits. At a cut between two pairs the list has to be one that the left side can answer and one that
the right side can produce. Asking for both gives closed sets without a halt from m = 5 on (m - 1 visits remembered,
`region/past.py patterns`), and they are close to the truth: 4, 8, 15, 26, 47, 87, 151 patterns of 1 to 7 visits, where
20,000 real rounds show 4, 8, 15, 26, 47, 85, 144. With m up to 13 they still allow eight losses in a row.

**A past does not prevent a fall.** With the right part of the tape run backwards, `region/fallsearch.cpp` finds
tapes that lose four in a row after 1, 2, 3, 4, 5, 7, 8 and 9 given earlier rounds. Two were run on the machine
(`region/past.py chain`), for example block lengths 11, 13, 13, 14, 15, 14, 15, 15, 16, 17, then 16, 15, 14, 13.

**How often.**

| start | rounds or tapes | three losses in a row | four in a row |
|---|---|---|---|
| uniformly random tape, first rounds | 807,874,560 tapes | 5,425,255 | 192 |
| blank tape (from round 1,000) | 300,000,000 rounds | 758,346 | 0 |
| three random tapes of 6,000 pairs, long runs | 630,000,000 rounds | 1,593,053 | 1 |

The one case is at round 2,582,858 after a random start (seed 3), in a round that read 67 pairs of a region of two
million, so on tape written by the machine. That run has settled to the statistics of the real one: 0.29 words a round,
and in 200,000 pairs the same 62 of 64 words of 6 bits (`100010` and `101010` missing).

**What it means.** No property that all such tapes share can limit a fall to 3 in a row, and nothing suggests a limit
at a larger number. Long falls look very rare (four in a row about once in 10^9 rounds) rather than impossible, while
the block grows by 0.29 words a round. So the open condition has the shape of the probabilistic cryptids: practically
certain, with no known method of proof. A proof would have to use the start from the blank tape.

```sh
cd holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/region
python3 past.py patterns && python3 past.py chain                                     # 2 s
gcc -O2 -o /tmp/psim ../c/psim.c && /tmp/psim 1000 1 /tmp/L1e3.txt > /dev/null
gcc -O2 -o /tmp/fastround fastround.c && /tmp/fastround /tmp/L1e3.txt 300000000 -2    # 20 minutes, 270 MB
python3 past.py start 3 > /tmp/s3.txt && /tmp/fastround /tmp/s3.txt 2600000 -2        # 10 s: four in a row
g++ -O3 -march=native -o /tmp/fallrate fallrate.cpp && /tmp/fallrate 1 280            # 5 minutes, 50 of 2*10^8 tapes
python3 past.py targets 3 > /tmp/p3.txt && /tmp/fallsearch 3000000 250 6 0.1 < /tmp/p3.txt    # 1 minute
```

## Next steps

* The block: no local rule can do it (section above). Low priority unless the start from the blank tape gives a handle.
* (Done by the round lemma.) Find the language of the words right of the head. They are built by only two processes: D moving left turns
  `0 1^m` (m ≥ 1) into `a a 1^(m-1)`, and E's returns (`<D a a`, `<D 1 b`, `<D 1 0`). The halt needs
  `0 1 1 <D` in front of `0` or `b` with no `b` to eat the two a's (`E> b a -> <D 1 b`), so the invariant has to say
  when a `b` stands in front; a context-free or counting description may be needed (regular n-gram ones fail).
* With the invariant: a closed-language proof on the pair machine (`lean/Pairs.lean` has the moves), started from the
  configuration after round 387, which `native_decide` reaches from blank tape.

## Pages

- [`pages/holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/explainer.html`](../../pages/holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/explainer.html)
- [`pages/holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/proof-status.html`](../../pages/holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/lean/check.sh
cd holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC
python3 py/pairs.py table && python3 py/pairs.py check                   # the pair machine, against the plain machine
python3 py/pairs.py ctable | diff - c/tab.h && python3 py/pairs.py lean | diff - lean/Pairs.lean
python3 py/rules.py | diff - lean/Rules.lean
gcc -O2 -o /tmp/psim c/psim.c && /tmp/psim 1000000        # 10^6 rounds, 10^13 steps, about 12 s; 30000000: 10 minutes, 1 GB of address space
/tmp/psim 20000 0 | grep ^end; /tmp/psim 20000 1 | grep ^end           # without and with the block jumps: same steps
```
