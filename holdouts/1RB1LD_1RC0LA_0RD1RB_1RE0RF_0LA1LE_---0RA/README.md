# 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA

bbchallenge id 164391. One of the six-state holdouts whose halting from blank tape is open. The tape is a counter written as blocks of ones of lengths 6j+1; its rule is not decoded.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1LD |
| B | 1RC | 0LA |
| C | 0RD | 1RB |
| D | 1RE | 0RF |
| E | 0LA | 1LE |
| F | --- | 0RA |

## What it does

The tape, read left to right, is a block `(100)^n` followed by a list of blocks of ones separated by `00`:

```
(100)^n  1^5 00 (1^7 00)^m1  ...  (1^13 00)^m2  ...  (1^19 00)^m3  ...  (1^25 00)^m4  ...
```

Almost all the blocks have length 6j+1 (7, 13, 19, 25, 31, 37, 43, ...), grouped by length in increasing order;
between two groups, and at the right end, there are a few short blocks (1, 3, 5, 9, 11, ...) where the work is going
on. Examples at the right end of the visited tape (n = the `(100)` count, then the block lengths, `7^54` for 54
blocks of length 7):

```
step   1,153,586   n=76   5 7^54 5 1^2 15 19^11 17 1 5 29 31 13 29 1^2 7 3 1
step   7,772,173   n=75   5 7^123 1 11 13^30 11 1^2 17 19^18 1 11 23 25^6 1 11 29 31^2 35^2 1^2 41^2 1^2 15 5
step  20,110,251   n=140  3 7^220 5 1^2 11 13^26 1 5 17 19^42 7 1 21 25^5 13 29 31^7 35 37 7 1 39 23 7 1 3 1^2 13 1
```

So it behaves like a counter with one digit per block length: the multiplicities of the 7s, 13s, 19s, ... change
from sweep to sweep, a new length appears from time to time (the number of groups grows slowly: lengths up to 31 at
10^6 steps, up to 37 or more at 2·10^7) and the `(100)` block on the left grows and shrinks. The head sweeps the whole tape again and again, each
sweep adding a few cells, so the width grows like the square root of the step count (width about the square root
of the step count, within 3%, from 10^4 to 2.5·10^7 steps). On the way it stops to rewrite the short blocks between
groups. How the multiplicities and the left block change at a group boundary has not been worked out.

The machine halts only in F reading 0, which needs D to read a 1 with a 0 to its right.

## Does it halt?

Unknown. Direct simulation: no halt in 10^11 steps. No rule for the counter is known, so there is no map to iterate
and no heuristic yet. **Open.**

## For later

Stopped at: the shape of the tape (above) only. Next steps:

1. Record, at each sweep, the list (n; lengths of all blocks) and find how one sweep changes it. Since the groups
   are separated by short blocks, a sweep is probably a carry that moves from group to group; look for the rule at
   one group boundary (`1^(6j+1) 00 <short blocks> 00 1^(6j+7)`) with `bbtools.symtm`, using contexts for the rest.
2. With that rule, write the counter map, check it against `tools/c/tmrun.c` runs, and iterate it much further.
3. Then prove its pieces with `bbtools.symtm` and chain them in Lean, as for the three-counter reductions of other
   holdouts in this collection.

## Status

**23 December 2026.** `halts_iff` (`lean/Engine.lean`): the machine halts from blank tape if and only if a macro engine with proved rules stops. Kernel only, no hypothesis. The machine is still open.

**7 December 2026.** The counter's rule is now an observed map (below, `py/levels.py`): at each phase change every level takes half the count of the level before. Not proved; the machine is still open.

Open. Lean (`lean/Blank.lean`): the halting configurations (`step_none_iff`), no halt in 10,000 steps by the
kernel, in 10,000,000 by `native_decide`. C (`tools/c/tmrun.c`): no halt in 10^11 steps.

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 3.07x10^14 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 1.01x10^10 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 1,600 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA 400
```

## Map (7 December 2026)

The tape is a reservoir of 1-blocks, then levels of blocks `1^(6j+1) 00`, each level headed by a block of length 6j−1. The head reaches the right end only at phase changes. Let c_j be the count on level j before a change and c'_j after it. `py/levels.py` measures, at the 41 phase changes from 2.4·10^6 to 1.67·10^10 steps (about 2 minutes; the first two changes, before 2·10^6 steps, are left out of the check):

- c'_{j+1} = c_j / 2, off by between −3 and +1 on levels 2–6;
- c'_1 = c_0 / 2 ± 6;
- c'_0 / c_1 between 1.6 and 2.94, about 2.5 at most changes.

Where the first halving comes from can be seen in the run. Between phase changes the head works in cycles of about 6,000 steps (near 6.5·10^6 steps), and each cycle takes two blocks `1 00` from the reservoir and adds one `1^7 00` to level 1: from 6.50·10^6 to 6.59·10^6 steps the reservoir went from 193 to 155 blocks and level 1 from 26 to 45. Inside a cycle a conversion travels along the levels, recoding each block `1^(6j+1) 00` as `110 (10)^(3j)`, which has the same length, and back again. The rewrite is now proved for every level and length (`lean/Levels.lean`): A going left over c blocks `1^(6j+1) 00`, with `10` next to the head, turns each into `110 (10)^(3j)` (`crossA`), and C going right over c such units, with a `1` behind the head, turns each back into a block written `00 1^(6j+1)` from the left (`crossC`). One block is a symbolic rule (`block_A`, 30j+5 steps; `block_C`, 6j+7 steps, in `lean/Rules.lean`, written by `py/rules.py`), and a level follows by induction on c. Near 6.5·10^6 steps one cycle is: C goes right from the reservoir (cell about 580) to a turning point inside level 2 (about 1,210), then A comes back left, about 6,000 steps in all. The turning point moves from cycle to cycle, so the cycles nest like the carries of a counter. What is not proved yet is the two turns: at the reservoir, where two blocks are taken and level 1 gains one, and inside the higher level. With those, the halving map would follow by induction on the levels.

So two phases multiply the counts by about 1.25, counts fall by a factor of about 5 every two levels, and they alternate small and big between phases. Observed, not proved; no Lean rule yet. No decision.

## Block accelerator and phase-change lists (14 December 2026)

`py/blockrun.py` runs the machine exactly on a run-length coded tape. It jumps over a whole level with the proved
`crossA` / `crossC` of `lean/Levels.lean`, and over any other run of equal words when one copy, simulated cell by
cell, is entered and left in the same state (so every copy behaves the same). Everything else is simulated step by
step. The one word that needed the second kind is a pair of level-(j+1) blocks caught by the turning head,
`1^(6j+3) 0 110 110 (10)^(3j+4)`, and its rotations. Its cost grows like the square root of the step count:
10^10 steps take about 90 s. Its tape at 10^10 steps (and at 10^8, 10^9) is equal, cell for cell, to that of a direct
simulation.

`python3 py/blockrun.py 1e12 --log data/phases.jsonl` logs the tape at every phase change. `data/phases.jsonl`
holds the 55 phase changes up to step 928,783,576,679 (the run went on to step 1,000,001,087,744 in 23 minutes without a halt). `py/phasemap.py` splits each list into levels:

```
380,356,589,873  [] 0:18335  [5] 1:30166  [1 11] 2:3666  [15] 3:6035  [7 1 21] 4:737  [7 1 29] 5:1203  [1 35] 6:146 ...
```

(`[...]` are the short blocks in front of a level, `j:c` is c blocks of length 6j+1). Over all 53 consecutive
pairs, every level gets floor(c_j / 2) or one block less: c'_(j+1) = floor(c_j / 2) − e with e = 0 in 270 and e = 1
in 117 of the 387 comparisons. The halving map above is therefore exact up to one bit per level. The bit is not local. It is not fixed by the level's own count mod 4, by the short blocks next to it, or by any
three of these together with the parities and residues of the neighbouring levels and the reservoir. `py/bitscreen.py`
makes 288 comparisons away from the top levels, and every choice of up to three features leaves at least 45 conflicts. Within a phase, the run first rewrites the
levels from the top down, then rebuilds them from the bottom up out of the reservoir. Level j+1 is filled while
level j is drained, so the lost block comes from how that refill lines up with the reservoir's own cycle
(15 December 2026). The rule is not decoded. Halting needs C to read 0 with `1 0` to its
right (then D1, F0). In the first 10^9 steps C reads 0 before a 1 17,430 times, and every time the cell after is
also 1: it is the head of a unit `110 (10)^(3j)`. Changing one short block to an even length in a phase-change
tape (9 tries) did not make the machine halt within the next 3·10^8 steps.

**The bit is a carry (15 December 2026, observed).** `py/carry.py` samples the level counts each time the head
crosses the reservoir (to 2·10^10 steps, 215 level passes). The left pass pairs levels off from the top down, two
blocks per sample, and the new count on level j+1 is the number of samples in which level j lost blocks. A level's
pass starts by losing 1 block when a carry comes in from the level above and 2 when none does, and it ends by losing
3 (a carry goes out) or 4. The pass ends with 3 exactly when count + carry in is odd (64, 45, 56, 49 passes in the
four cases, one exception). Between two levels the carry passes unchanged when 1, 2 or 4 short blocks (header
included) lie between them (37, 28, 52 cases), and it flips when 3 or 5 do (50 and 3 cases, no exception). So the
correction e is a carry running down the levels, like a binary decrement with the junk blocks as a mask. Changing
one level's count by ±1 in a phase-change tape flips the bits of the levels below it, and ±2 changes nothing.
Still missing for an iterable map: the counts at the start of the pass differ by one block from the phase-change
counts in 35 of 288 cases (the pre-pass rewrites headers and junk), the carry into the top level, and how the
short blocks evolve from phase to phase.

**A phase in PR 82's rules (15 December 2026).** busycoq PR 82's fast engine, ported to this table (`engine/OD2.v`),
is a symbolic model of the whole phase. `engine/build.sh` compiles it with Coq 8.20 and extracts it to OCaml.
`engine/rules` then labels every fast step with the PR 82 rule it applies. Mirrored, a block 1^(2n+1) 00 is PR 82's
`D_word n`: level j is D(3j), its header D(3j−1), the reservoir D(0). The engine's tape, each time the head is at the
top end, is exactly the phase-change tape of `data/phases.jsonl`. The run is a sequence of rounds of about 100 to 300
fast steps each:

- The sweep goes from the top end down to the reservoir. `pairsR` turns each level's D(3j)^x into
  PL(3j−2)^⌊x/2⌋. The defect rules handle a single word followed by another: `rule_defect2D` eats the next word,
  and `rule_defect0D` and `rule_defect1D` turn back up. So a leftover word just above a level eats that level's first
  block; this is the one-block difference between a phase-change count and the count the sweep pairs.
- The return goes from the reservoir back up. `returnsP_J` turns PL^k into k blocks D(3j+3) of the next level.
  `returnsP_L` turns PL^k into k−1 blocks and one header D(3j+2). Each block costs 2j−1 calls. A call first turns two
  reservoir blocks into one level-1 block (`calls_collision`). Once the reservoir is empty, a call adds two reservoir
  blocks at the blank end instead (`calls_blank`). In state J, a word S(n) comes back as D(n+1) (`rule_leftJ`): this
  is the carry.
- The round map is local. `engine/roundmap.py` reads the rule log up to fast step 300,000: 457 rounds, levels up
  to 64, counts up to about 10^22. It writes the words between level j and level j−1 (the gap below level j) as a
  header D(3j−1) or D(3j−2), small words D(0) to D(4), and larger words X whose values move by fixed steps. Three
  tables then decide everything inside the tape:
  - The blocks of level j eaten in the sweep follow from the gap above it and the parity of x_{j+1}. This is the
    top-down carry. The table has 49 keys over 13,674 cases.
  - ⌊x_j/2⌋ minus the new count of level j+1 follows from the parities of x_j and x_{j+1} and the gap above level
    j. The table has 94 keys over 13,547 cases.
  - The next round's gap below level j+1 follows from the gap below level j and the parities of x_j and x_{j−1}.
    The table has 91 keys over 13,406 cases.

  No key ever has two outcomes. Tables learned from the first 197 rounds predict every later case whose key they
  have seen: 11,119, 11,019 and 10,941 cases. Only 22 or 23 cases fall under one new key in each of the two last
  tables. The table sizes were 47, 81 and 79 at round 96 and 49, 92 and 90 at round 197, so they are close to
  closed. A logged phase change sometimes spans two rounds.

The tables do not reach the top end. `engine/topend.py` counts levels with 0 or 1 blocks as levels too and rebuilds
the three tables over all levels. Inside the tape they stay almost deterministic, but at the top two levels about 2/3
of the 341 cases fall under keys with two outcomes, nearly all where the level above is empty or skipped. The top end
depends on more than the gap and parities, probably on the pending calls of the top raw episode.

Halting needs a raw (cell-by-cell) step, because the macro rules are proved for this table (PR 813). Raw steps only
happen at the top end and at the reservoir end once the reservoir is empty. The table halts only when B reads 0 with
0, 1, 0 to its left, that is when C reads 0 with 1 then 0 next. Over 33,554,432 fast steps (a tape of about 10^262
cells), `engine/nearmiss` finds 2,979 raw steps where C reads 0 with a 1 next. Every time, the deciding third cell is
the first cell of an S0 word (2,974 times, mostly the reservoir refill `1001 S0 S2 S3^n`) or of a `1101` run (5 times).
That second context is exactly where PR 82's partner halts: its engine stops at fast step 2,160,351 in the same
context, with the same top word D612. The extra 1 this table carries next to the head puts a 1 in the critical cell.
Changing the top three words by ±1 or ±2 at 7,612 starts of raw stretches gave no halt within 3,000 fast steps. These
are observations, not proofs. The composed engine's soundness for this table is not proved; it was checked against
direct simulation up to 9.2 million steps.

For a much deeper run, see `holdouts/REDUCED_EQUIVALENCE_SCREEN.md`: busycoq PR 82's engine, ported to this table
(`OD2.v`), runs 33,554,432 fast steps without a halt, to a tape of about 10^262 cells.

## Top-end-only simulator (21 December 2026)

The round tables above stop at the top end, so `engine/topsim.ml` looks at the top end on its own (brainstorm-30
item 17). A top-end state is an engine state with the head at the top end. Its *window* is every word above the first
level run with more than 4 blocks; that run and everything below it is the *stub*. `topsim` keeps the window exactly,
grafts it onto a stub cut from another real engine state (words above 8 shift with the boundary level), and runs PR 82's
engine to the next top-end visit. In the abstract form a word D(n) is written `R+o` when n = 3B+o for the boundary level
B, as its value when n ≤ 8, and as `X0`/`X1`/`X2` (n mod 3) otherwise; counts above 4 are written `n`.

What it shows (all observed on the engine, not proved):

- **The window only listens to the tape below during a round.** Over 33,554,432 fast steps the head visits the top end
  125,798 times; 4,115 of the steps between visits contain a level return (a round), the rest are short top-end work
  such as the countdown of one top word by 1 every 5 visits. Grafting 280 real windows onto random stubs (1,120
  grafts): in all 1,016 grafts of steps without a return the next window is the same as in the real run; all 90
  disagreements are in steps with a return, where the level just below the window brings in its gap and its halved
  count (the gap moves up one level per round, as in the gap table above).
- **No finite closed set at the word level.** A breadth-first search of abstract windows, each step grafted onto 3
  random real stubs:
  - with any stub, the number of windows grows by about 1.5 per step (127,360 at depth 17), and the top drifts to 14
    sparse levels and offsets up to R+43, while the real run never has more than 4 sparse levels or offsets past R+24;
  - with stubs whose boundary run has at least 14 blocks, the window keeps the real run's shape (offsets ≤ R+23) but
    still gains about 3,500 new windows per step (63,343 at depth 57).

  The real run itself never repeats much either: 12,853 distinct abstract windows in 125,798 visits, still growing at
  the end. The window is a string of about 9 to 25 words over about 90 kinds, and every round rewrites it.
- **No local (k-gram) closed set.** The real run's windows use 89 word kinds, 1,444 pairs and 7,430 triples of adjacent
  words in 33,554,432 fast steps (the pair list has almost stopped growing). Sampling windows from these lists
  (weighted by frequency), one engine step leaves the pair list in 16% and the triple list in 44% of 4,000 samples. Such
  lists allow level words in impossible orders, so an invariant needs at least the level order and, by the drift above,
  the sizes of the levels below.
- **No halt in the model.** In about 760,000 simulated top steps (the searches plus the samples) the engine never
  stopped. Every near miss at the top (C reading 0 with a 1 next) has a 1 in the deciding third cell: `01 S0 ...` (an
  S word starts with 1), `0 1 1101 1`, and, only with arbitrary stubs, `01 1 0 1`.

**Grammar screen (same day).** A grammar for the window instead of a list, with the count law taken from the real run:

- *Count law.* The boundary run always has at least twice the blocks of the lowest sparse level above it; with no
  sparse level it has 5 to 17 blocks (mostly 5 or 6). So the bound is two-sided.
- *Pieces.* Read with each `R` word relabelled against the next level below it (so level order is built in), a
  level together with the words below it down to the next level takes only 1,433 forms in 33,554,432 fast steps (the
  last 30% of the run adds 19). The words above the top level do not settle: 10,506 forms, still growing.
- *Junk order matters.* If those top words may come in any order (`sclosure`), the engine halts on some samples: the
  halting windows carry raw words `1`, `0`, `10` in places the real run never puts them. So any invariant must keep the
  real order of the raw words near the head.
- *Zone-tagged pairs and triples* (`tclosure`; words tagged by zone: above the first empty-level header, among the
  empty-level headers, among the levels) with the count law: widening the grammar by every new pair or triple and
  sampling again, the share of samples that stay inside rises to 99.3% (pairs) and about 88% after 6 rounds (triples,
  still rising), with no halt in about 75,000 samples. But in every round 4 to 7% of samples produce a word the real
  run never shows. With pairs these are repeated raw words near the head (`10 10`, `1100`, `11 11`); with triples they
  are almost only a level two levels up, skipping an empty level, holding 2 to 4 blocks (`L2^k`), under every count rule
  tried (×2, ×4, ×6 lower bounds, or counts drawn from the real run given the lowest sparse level). Making each level
  with its gap one symbol does not remove it.

So the remaining gap is the joint law of the counts of the sparse top levels: they must come from the halving map
(⌊c/2⌋ or one less) applied to a small counter state for the top two or three levels, not from independent draws.

**With real counts (same day, `cclosure`).** Taking the level skeleton (each sparse level with its count) and the
whole lower tape from one of 1,581 real states, and drawing only the words from the grammar (zone-tagged triples,
each level with its gap one symbol, learned on 33,554,432 fast steps: 14,580 triples over 772 symbols), the words the
real run never shows fall to about 0.2% of runs (5 to 7% with sampled counts), and the skipped-level runs with
several blocks almost vanish. Widening for 10 rounds, the share of runs leaving the triples falls from 17% to about
4%, and the grammar grows by about 80 triples (0.5%) a round. No halt in about 50,000 such runs. Making the small top
words one free class does not help: raw-word escapes come back unless the two words after each raw word stay exact.
So with the halving map's real counts the grammar is close to closed. What still grows is the order of the small
words above the top level.

**Where the small top words come from (same day, `engine/zone_rules.py`).** Over the first 33,554,432 fast steps
(125,798 top-end visits) the words above the top level number 3 to 24. Between visits without a level return only the
first 3 to 9 words change, and five rewrites (small words exact, long words as variables) cover 85% of these visits
and ten cover 95%. They form one five-visit cycle near the head that takes 1 off the word after it each time round
(`0 1 11 D4 D2 10 D2 D0^2 v -> D1 D3 D0^2 D3 D0^2 v-1`). The rest are the same cycle starting again after a round.
So between rounds the order of the small words never changes. A level return rewrites the whole zone (4 to 19 words),
and the result is not set by the zone: of 32 zones (with the top level and its count) seen more than once before a
return, 30 gave two different results. With the three words below the top level added, no zone gives two results.
The new zone holds the words from just below the top level, brought up with small words between them. So the order of
the small top words is copied up from below in each round, and no rule for the top end on its own can give it. A
closed set has to carry the top level together with the words under it, which is the multi-level counter itself.

```sh
sh engine/build.sh BUSYCOQ/verify          # also builds engine/topsim
engine/topsim dump 600000 150000 20 > st.txt     # 98 real top-end states to cut stubs from
engine/topsim check st.txt 4 8                   # graft test
engine/topsim bfs st.txt 3 4 8 150000            # free stubs; add a last argument 14 for stubs with >= 14 boundary blocks
engine/topsim real 33554432 4 8                  # k-gram lists of the real run (about 30 minutes)
engine/topsim closure st.txt 2 4 8 4000 w        # k-gram closure sample
engine/topsim rreal 3000000 4 8                  # bcount.txt (boundary count against lowest sparse level count)
K=3 engine/topsim treal 33554432 4 8             # zone-tagged triples (tgram.txt)
K=3 BC=bcount.txt engine/topsim tclosure st.txt 4 8 2000 5 2 40 w 1   # one widening round (writes tgram_next.txt)
VU=1 K=3 engine/topsim treal 33554432 4 8; VU=1 K=3 engine/topsim cclosure st.txt 4 8 2000 1   # real counts
engine/edges 33554432 > e.txt; python3 engine/zone_rules.py e.txt   # rewrites of the top words
```

## Macro engine and halts-iff in Lean (23 December 2026)

`lean/Engine.lean` is a macro engine for this machine with its soundness proved, and the theorem

```lean
theorem halts_iff : HaltsFromBlank ↔ ∃ k, run k node0 = none
```

The machine halts from blank tape if and only if the engine, started on the empty tape, stops. There is no
hypothesis, and the proof uses the kernel alone (axioms `propext` and `Quot.sound`). The machine is still open:
the theorem moves the halting question to the engine, it does not answer it.

The engine keeps the tape as two lists of items, nearest the head first. An item is a stretch of plain cells or a
run `w^k` of one word, where `w` is `D n` (the block `1^(2n+1) 00`), `S n`, `PL n` or `110`, and `k` is a number of
any size. One move is one machine step on this tape, then as many run rules as apply:

| rule | what it does | from |
|---|---|---|
| `mRight`, `mLeft` | a run of blocks `D n` becomes a run of `S n` on the sweep down, and comes back on the way up | PR 82 `rule_right`, `rule_left` |
| `mPairs` | a run of `D (n+2)` is paired off into half as many `PL n` | PR 82 `pairsR` |
| `mRetJ`, `mRetL` | a run of `PL (3n+1)` comes back as blocks `D (3n+6)` of the next level, for `2n+1` calls each | PR 82 `returnsP_J`, `returnsP_L` |
| `callsF` | the calls are paid by the reservoir: two blocks `100` per call while it lasts (`calls_collision`), and two new blocks per call at the `1` that ends the tape (`calls_end`) | PR 82, and `r_end` |
| `mZ`, `mZJ` | the head crosses the reservoir, turning `100` into `110`, and comes back | new: `r_Z`, `r_ZJ` |
| `mLoopL`, `mLoopJ` | a word `(10)^b (111)^c` written as plain cells makes all its calls together | PR 82 `loopL`, `loopJ` |
| `mTurnB`, `mEvenB` | a left sweep that meets `11` turns on the block behind it, for a block alone and for a block with one more `1` in front | new: `r_turnB`, `r_evenB` |
| `mLeftW` | the left rule for one word `S n` written as plain cells | PR 82 `rule_left`, `rule_leftJ` |
| `mDefect` | a `10` in front of two blocks that do not pair: the three defect rules | PR 82 `rule_defect0D`, `rule_defect1D`, `rule_defect2D` |
| `mPaired`, `mEven` | a `1010` in front of a block, and a block with one more `1` in front, on the sweep down | PR 82 `rule_paired` (for one `1010`), `rule_even` |
| `mScanB`, `mCollB`, `mFinB` | state B walks over `(01)^k`; collision and the end of a `PL` word on plain cells | PR 82 `scanB`, `rule_collision`, `rule_finishP` |

Where no rule applies the engine steps cell by cell, so it never gets stuck, and it stops only on the halting
transition. `r_end`, `r_Z` and `r_ZJ` are not in busycoq PR 82: its table has blank tape where this one keeps a
single `1` at the reservoir end, and they are what this table does there. `r_turnB` and `r_evenB` are not PR 82 rules
either; they came from profiling which cell steps the engine still made.

The files, in the order `lean/check.sh` checks them:

- `lean/Macro.lean`: the 23 base rules for one word, for every parameter and every tape around them. Written by
  `py/macro_rules.py` with `tools/py/bbtools/symtm.py`.
- `lean/Calls.lean`: runs of words, calls and returns, by hand after Section 2 of PR 82's Rocq file.
- `lean/Engine.lean`: the items, the engine, `F_sound` (a move is at least one machine step and nothing else) and
  `halts_iff`.
- `lean/EngineRun.lean`: prints the axioms of `halts_iff`, and runs the engine (`lean --run`).

This is the 21 December conclusion turned into a statement. The top end has no model of its own, so the engine
models the whole counter and leaves both ends to cell steps. The first version had only the first five rows of the table and reached 573,806,404,502 cells (2^39) in
30,000,000 moves. The other rows were added the same day, each after profiling which cell steps the engine still
made. With the rules for single words (rows 6 to 8), 10,000,000 moves reach about 6.08·10^29 cells (2^98, 8
minutes in Lean's interpreter). With PR 82's defect rules and the rules on plain cells (the last three rows),
`lean --run EngineRun.lean 300000` gives 203,188,249,584,109,482,384,197,377,490,216,824 cells (2^117) after
300,000 moves (80 seconds), without stopping. Since the width grows like the square root of the step count, that is
roughly 10^70 machine steps (an estimate; the engine does not count steps). In the prototype about one move in
seven is still a cell step.

**The two holdouts with the same table.** `halts_iff_node` is the same theorem from any tape and state the engine
can write down. `lean/Siblings.lean` (written by `py/siblings.py`) uses it for
[`1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC`](../1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC/README.md) (this table
started in state D) and [`1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE`](../1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE/README.md)
(started in state B): each halts from blank tape if and only if the engine, started on the empty tape in that state,
stops (`H42170Sib.halts_iff`, `H160345Sib.halts_iff`). `lean --run EngineRun.lean 300000 D` and `... B` run those
starts: about 4.6·10^54 (2^181) and 5.9·10^32 (2^108) cells after 300,000 moves, no stop. Compiled (`lean/bigrun.sh`), 6,000,000
moves take about 10 minutes and reach 2^676 cells from D and 2^616 from B, no stop (25 December 2026).

**Where the engine could stop (23 December 2026, observed, not proved).** The engine stops only on a cell step,
and the table halts only when C reads 0 with 1 then 0 next. With the full rule set, `py/rawcensus.py` logs every
cell step of 1,500,000 prototype moves (a tape of more than 2^100 cells) from each of the three start states A, D
and B:

- The cell steps use the same 24 windows (state and three cells from the head) from all three starts, all seen
  within the first 230 moves. None is next to a halt: D reads a 1 only with a 1 after it, and F only reads 1.
- At a cell step, B and C read a 0 only at the blank end of the tape, with nothing but blank from the head on. Inside
  the tape, every 0 that B meets is taken by a rule (`mScanB`, `mCollB`, `mFinB`).
- The rules hand over to C only on cells `101`, and to B on a 0 only at the blank end.

So a stop would need the words toward the top end to begin `0010` when the engine is in a left sweep (state B) or
`010` after a return (state C), and in these runs they begin with 0 only where a rule covers it. This is not an
invariant yet. Wider windows do not settle: 8 cells left and 10 right of the head give 780, 911 and 844 windows
for the three starts, still growing at the end, and only 678 are common to all three. That agrees with the 21
December result: the order of the words near the head is copied up from the levels below, so a closed set of engine
states has to describe the whole counter, not the cells near the head.

`py/macroeng.py` is the Python prototype used to find the rule set. Its `check` mode replays every rule it applies
cell by cell (run to 8,000 moves with the full rule set; the replay gets long quickly).

## The engine and the top-end model as hunters (23 December 2026)

Two long hunts on the tools above (brainstorm-50 item 27). Both are observations on PR 82's engine extracted to OCaml;
the engine's soundness for this table is not proved.

- **The real run, 30 times further.** `engine/hunt` runs the engine from the blank tape with checkpoints. It reached
  1,000,000,000 fast steps without a halt (7.5 core-hours); the old limit was 33,554,432. The tape is then about
  2^4784 (10^1440) cells, against 10^262 before, and the largest level word is D(8589). At 33,554,432 fast steps it
  gives the same tape size as the earlier run (2^873 cells), and a run that is killed and resumed gives the same
  state digest as an uninterrupted one. Cost per fast step grows with the state (96,000 steps a second at the start,
  about 25,000 at the end), so each further doubling costs about four times more.
- **Near misses of the real run.** C read 0 with a 1 next 16,197 times. In 16,177 the next cell is the first cell of
  an S0 word and in 20 it is the first cell of a `1101` run, the same two contexts as before; no third context turned
  up. The count grows like the number of rounds (2,978 at 33,554,432 fast steps).
- **The model, one step per sample.** `topsim chunt` is `cclosure` (real level counts and lower tape, top words
  drawn from the widened triple grammar) as a long run in batches. 11,038,000 trials gave 5,153,234 runs of one
  top-end step (the other trials draw a window outside the grammar and are dropped). The engine never stopped.
  95.6% of the runs end inside the grammar, 4.4% outside, as in the 50,000-run screen. Near misses: 13,995 at an S0
  word, 14 at a `1101` run, and 5 of the kind `01 1 0 1`, which the 21 December screen saw only with arbitrary
  lower tapes; its deciding cell is a 1 too.
- **The model, 20 further visits per sample** (`CHAIN=20`). 424,629 sampled windows, each followed for 20 more
  top-end visits on the engine: 8,492,580 steps, no stop. Near misses: 250,461 at an S0 word, 1,232 at a `1101` run,
  52 of the kind `01 1 0 1`.

So neither the real run to 10^1440 cells nor 13.6 million model steps from grammar-sampled windows found a halt or a
new near-miss context. The checkpoints are the longrun jobs `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA-engine-hunt`
(done) and `-model-hunt-1step`, `-model-hunt-chain20` (paused, resumable).

```sh
LR_CKPT=ck engine/hunt run 1000000000      # checkpoint every 150 s in $LR_CKPT; STOP.txt if the engine has no next step
LR_CKPT=ck engine/hunt verify              # replay the last 100,000 fast steps of the checkpoint
LR_CKPT=ck engine/hunt info                # tape length and largest level
VU=1 K=3 LR_CKPT=ck engine/topsim chunt st.txt 4 8 40000000 100000            # needs tgram.txt (the treal grammar)
VU=1 K=3 CHAIN=20 LR_CKPT=ck engine/topsim chunt st.txt 4 8 4000000 5000000
```

## In step with a machine of another table (27 December 2026)

This machine and [`1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF`](../1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF/README.md) have different tables, and their runs from blank tape stay in step: again and again the two
tapes are the same except for one extra cell next to one of the heads. Lean proves (`PairI.in_step`, `lean/StepPairs.lean`) that
11 such positions follow one another for ever, whatever stands farther out on the tape, unless the cells next to the
heads show one of three events: the first makes one machine halt, the second the other, and after the third they can
part. So neither machine can halt before one of the three comes up. The events can be read off
one table: neither machine halts if every 0 that this machine's state C reads is the start of `000` or `0110`
(`neither_halts`). **In the real runs an event does come up**, the third one, after 808,640 moves of that table's proved engine, at a tape of
about 2<sup>241</sup> cells. Up to there the two machines share one run; from there they can part, so their questions stay
two questions.

**How long both run (Lean).** [`Fast.lean`](lean/Fast.lean) is a faster macro engine for that table, proved for every tape: a rule costs the same for every
block length, and calls to the far end skip the blocks between. Run on a copy of the table that halts at an event
([`CalmMachine.lean`](lean/CalmMachine.lean), [`CalmPair.lean`](lean/CalmPair.lean)), it gets to the event itself, and with that this machine **does not halt in its first 10<sup>72</sup> steps**
(`CalmLong.firstI`, `native_decide`). The engine for the table itself goes on: 150,000,000 rules, a tape of 2<sup>1955</sup> cells, so **no halt in
the first 10<sup>588</sup> steps** (`FastLong.longI`, `native_decide`).

All three pairs with these two tables are described in
[EQUIVALENCES.md](../EQUIVALENCES.md#two-tables-in-step-three-pairs-of-open-machines-27-december-2026).

## Pages

- [`pages/holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/explainer.html`](../../pages/holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/explainer.html)
- [`pages/holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/proof-status.html`](../../pages/holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/check.sh
gcc -O2 -o /tmp/tmrun tools/c/tmrun.c && /tmp/tmrun 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA 100000000000     # running 100000000000 195666
python3 holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/py/blockrun.py --check 3e6     # block accelerator against a direct run
python3 holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/py/macroeng.py 150000 check   # prototype engine, every run rule replayed cell by cell
python3 -B holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/py/steppairs.py --dump > /tmp/moves.txt     # the certificate of lean/StepPairs.lean as moves
g++ -O2 -o /tmp/steppairs holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/engine/steppairs.cpp && /tmp/steppairs /tmp/moves.txt 0 1e9     # follow a real pair with them
python3 -B holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/py/calmrun.py     # writes lean/CalmRun.lean (after check.sh)
python3 -B holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/py/rulecheck.py     # the run rules of the engine cannot hide an event
holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/check_long.sh     # the long runs of the six machines (half an hour)
holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/lean/bigrun.sh /tmp/bigrun && /tmp/bigrun 900000 100000 A     # the event of the first pair (2 minutes)
python3 holdouts/1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/py/phasemap.py                 # levels at the logged phase changes
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC`](../1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC/README.md): rename A→C, B→D, C→E, D→A, E→B, F→F; it is this table started in state D
- [`1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE`](../1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE/README.md): rename A→E, B→A, C→B, D→C, E→D, F→F; it is this table started in state B

<!-- end of related machines -->
