# The irregular region, round by round

Tools and findings for the region R of `R (0011)^k E>` (the word of bits left of the block). Results of 30 Nov 2026.
The explainer section "The region, round by round" is built from `section.html` (`put_section.py`, then
`python3 holdouts/build_pages.py 1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC`) and `pages/.../region.json`.

## Files

- `rounds.c`: `c/psim.c` plus per-round logging: the word each round read and wrote, the last 240 pairs at checkpoints,
  and (with `KLOG=1`) block length and depth of every round.
- `batch.c`: runs the exact pair machine from any `R (0011)^k E>`, one line of stdin per tape; stops at the left end of R.
- `roundsafe.py`: the round lemma (below), a post* saturation with an independent closure check; `lang` prints the
  minimal automata of the words right of the head.
- `gen_round_lean.py`: writes `../lean/RoundCert.lean` from the m = 3 automaton and checks it in Python first.
- `blockloss.py`: k' >= k - 1 for every region (below).
- `streak4.py`: follows the known end of the region across rounds (below); does not close.
- `streak.c`: `batch.c` that also reports the longest run of losing rounds and the numbers of losses and gains.
- `falls.py`, `fallsearch.cpp`: regions on which the block falls 4 and 5 rounds in a row (26 Dec, see the main README).
- `pert.py`: single-pair flips and random suffixes of the real region; `mkjson.py`: the explainer data.

```sh
cd holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/region
python3 roundsafe.py 3 && python3 roundsafe.py 6 - --k2 && python3 blockloss.py    # about 3 s
gcc -O2 -o /tmp/rounds rounds.c && gcc -O2 -o /tmp/batch batch.c
/tmp/rounds 10000060 1 - 0 0 1000 3000 10000 30000 100000 300000 1000000 3000000 10000000 | grep '^T' > /tmp/tails.txt   # 4 min
python3 mkjson.py /tmp/tails.txt ../../../pages/holdouts/1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/region.json
/tmp/rounds 100000 1 /tmp/R1e5.txt > /dev/null && python3 pert.py /tmp/R1e5.txt /tmp/batch
```

## Round lemma (Lean theorem; first found by computation)

After round 387 the machine is a two-stack system: L (left of the head) holds only bits, W (right) holds 0, 1, a, b.
`roundsafe.py` reads the pair table `c/tab.h`, keeps W exactly (a pushdown stack) and L as its top m pairs over
arbitrary bits below, and starts from `<D` with W in `(1aab)^k 1 0 blank`, k >= 1 (the tape right after `sweep_left`),
for every window. The reachable set is regular; with m = 3 it has 292 transitions, no halting move and no move of
A, C or F is reachable before E reaches the blank, only bits ever enter L, and a second pass checks the automaton closed
under every move. So: **for every region R (unbounded on the left) and k >= 1, a round cannot halt unless the head
reaches the left end of R.** With m = 6 and k >= 2 it also shows k' >= 1.

The automaton says what the right side looks like: away from the first few symbols next to the head, W is a string of
the pieces `1`, `aa`, `aab`, ending in `aab 1 0` before the blank. A b is always followed by 1 or a, never by 0,
which is why `E> b 0` never comes. (This is the language asked for in the old "Next steps"; it is regular once the
region is treated as unknown, and the earlier closures failed because they also had to cover the left end.)

Lean: `gen_round_lean.py` writes this automaton (with m = 3) as `../lean/RoundCert.lean`, 32 controls (state, side,
top 3 pairs of L) and 54 nodes / 253 edges for W, and `check` is evaluated by the kernel (`decide +kernel`, about
30 s). `../lean/Round.lean` proves that `check = true` makes the language an invariant of the machine on cells (every
pair move, both directions) until E meets the blank or the head comes within 8 cells of the left end, and
`../lean/RoundMain.lean` starts it after `sweep_left`: theorem `round_halts`, axioms `propext` and `Quot.sound` only.

## The block loses at most one word a round (trusted computation)

`blockloss.py` runs the same abstraction with the first two block words explicit and the rest of the block as one
stack symbol K = (1aab)^j. K may only be read by `B>` with `0 0 1` on top of the left side, which is `sweep_right`
(Lean); that pushes `1 M 001 001` with M = (0011)^(j-1) as one left-side symbol, and M may never be read again.
With a 10-pair window (12,044 transitions, closure re-checked) none of these flags is reachable and every round end
has M followed by at least two more `0011` words (or, with K empty, at least one): **for every region and k >= 2 a
round ends with k' >= k - 1.** So only a long run of losing rounds can empty the block; in the real run there were
never more than 3 in a row. No potential function on the last 3 to 16 pairs of the region makes the block's change
non-negative (the graph of region ends has negative cycles), so the reason the gains win is not local either.

## The end of the region decides the block's change

At every round start (rounds 1,000 to 200,000) the region ends in `001` or `111`. After a round that leaves it
ending in `111`, the block has just gained a word (91,578 of 91,578). After `001` the change is -1, 0 or +1, and the
last 10 pairs written decide which. In 199,000 rounds only one 9-pair ending (`111101001`) is followed by two
different changes.

*26 December: the second event is proved harmless (`lean/LeftEnd.lean`).*

So a halt needs one of two global events: the block is empty at the start of a round, or a round reads back to the
left end of the region (the start-up word). Both are unproved.

## What the region does (computed)

- Every round turns at an even run of zeros: the word read is `00 1...`, `0000 1...` or (88 rounds in 10^6)
  `000000 1...`, and its first 0 becomes a 1 (all 999,612 rounds from 388 to 10^6).
- Shallow rounds recur like a counter's low digits: in rounds 1,000 to 200,000, `00101001 -> 101111` is 7.8% of rounds,
  the top 10 rewrites 34%; but there are 74,255 different rewrites in 199,000 rounds.
- Depth (pairs of R read) over 3·10^7 rounds: 55% under 32; beyond ~500 the tail is exponential with scale about
  150 pairs (P(depth >= 512) = 5.6·10^-3, >= 1024: 1.8·10^-4, >= 2048: 2.3·10^-7). Max 2,731; R has 25,061,030 pairs.
- The frozen region (25 million pairs at 3·10^7 rounds): zero runs only of length 1, 2, 3, 4, 6 (2,404,343 / 3,134,735 /
  96,942 / 554,704 / 11,267); 62 of the 64 words of 6 bits occur, 2,610 of 4,096 of 12 bits; cut at `00`, no piece repeats
  more than 9 times in a row. No zones: a tokens-and-zones view (as for 1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE)
  shows only gray, so the explainer shows the rewrites instead.
- The block per round (10^6 rounds): -1 word 273,699, 0: 159,992, +1: 565,907, never more; at most 3 decreases in a
  row; never more than 3 words below its running maximum (k = 131 at round 400). Over 3·10^7 rounds: 4 below, once
  (round 1,498,303), never 5.

## Accounting for the block (computed)

- Length is conserved: at every round start 4k + |R| = 2t + const (t = round, |R| in pairs), checked exactly over 64,350
  rounds from round 10^5. So the block changes by (2 - d|R|)/4: a lost word is a round that grows the region by 6 pairs,
  no change 2 pairs, a gained word shrinks it by 2. **The block runs out only if the region grows faster than 2 pairs a
  round over a long stretch; it grows by 0.835.**
- There is no other linear invariant in the counts of words of up to 5 bits (plus the region's ending and k): the
  kernel of the per-round changes is exactly the length relation and the relations every string has.
  From 6 bits on the extra relations are the words that never occur (zero runs of 5, of 7 and more).
- The 0.29 words a round is not a property of the real region. 3,000 uniformly random regions of 6,000 bits with
  k = 40, 400 rounds each: 676,971 gains, 329,999 losses, net 0.289 a round, and never more than 3 losses in a row. All
  65,536 ways to replace the last 16 bits of the real region (3,000 pairs, k = 20, 60 rounds each): no halt, at most
  3 losses in a row (`streak.c`). So "at most 3 losses in a row" looks true for every region; it would follow from a version of
  `blockloss.py` that follows the window across rounds, but alone it does not keep the block from running out.
- The turn is not simply at the last even run of zeros (9% of rounds); the head often passes several even runs, so
  depth is set by a carry-like computation over the end of the region.

## At most 3 losses in a row? (computed evidence, no proof)

More tests: 200,000 regions of 2,000 bits (uniform, zero-heavy or one-heavy, and shuffled pieces of the real
region), k = 30, 12 rounds each (2.4·10^6 rounds): at most 3 losses in a row (9,267 runs reach 3). With the earlier
tests that is about 3.6·10^6 rounds on unrelated regions and 3·10^7 in the real run.

`streak4.py` tries to prove it. One round is saturated as in `blockloss.py`, but from a window whose top bits are
already known; since nothing below M (the pushed block) is ever read again, the pairs below M are kept in full. A round
end `X 1 M (0011)^2` gives k' = k - 1 + t with t the trailing `0011` words of `X 1`, and the next round starts from what
is known of `X 1` without them. The graph on known windows, from the empty window, should have no path of 4 losses.
It does: windows of 10 to 16 pairs (16: 84 windows, 375 edges, 2.6·10^7 transitions, 2 minutes) all keep a loop of
losses, for example `0111101001` -> `0111101001`. The loop is spurious (20,000 random regions ending in `0111101001`
never lose 4 in a row) and comes from losing rounds that read below the known part: in the real run a quarter of the
losing rounds read more than 40 pairs of the region, and their rewrites are long (`0000111110011110011001101001` ->
`1110011100100111010011100111101001`). In the 11 runs of 3 losses in rounds 10^5 to 10^5 + 3,000 each loss reads deeper than the one before and the third
leaves the region ending in `110010010011100111101001`; a window of about 36 pairs would be needed to carry that
through, far beyond what this method reaches (the cost grows about tenfold per 2 pairs).

## Perturbation and random regions (computed)

- All regions of up to 20 bits, k = 1 or 2, one round: none halts (1,048,576 regions of 20 bits: 811,705 finish,
  236,871 reach the left end). The block changes by -1 to +5 words, never less than -1.
- With k = 0 rounds do halt (11,591 of 65,536 regions of 16 bits).
- Real tape after 10^5 rounds, 2,000 more rounds: 513 single flips (depth 1 to 19,500) and 360 random suffixes
  (4 to 4,096 pairs): no halt, no move outside the D/E/B system.
- 600 random regions of 8,000 bits, 3,000 rounds: with k = 1 20 halt and with k = 2 5 halt, all after the block ran out
  in the first rounds; with k = 3 none. Surviving blocks end at 787 to ~950 words, 0.29 a round like the real run.
- With the left end open (blank beyond R, all moves allowed), short random regions halt often: the left end is where the
  danger is.

## Next steps

- Lean: k' >= k - 1 (`blockloss.py`) in the same style. Its window of 10 pairs (12,044 transitions; smaller windows
  leave a flag) is about 50 times the round lemma's certificate, too much for `decide +kernel` as it stands.
- The block: show k' >= k - 1 for every region (true for all regions of up to 20 bits) and a reason the
  increments win; the region's last pairs decide dk.
- The depth: a reason a round cannot read back across most of the region.

## The two global facts: what does not work (7 Dec 2026, leads item 22)

Item 22 asked for the two growth facts (the block never runs out; no round reads back to the start-up word) as
monotone inductions on the Lean macro moves. None was found; these are the measured obstacles (`global22.py`).

- **The block's drawdown is not bounded by 3.** Over 3·10^7 rounds (KLOG run below, 4 minutes) the block falls
  4 words below its running maximum once, at round 1,498,303 (k = 437,236), and never 5; runs of losing rounds are
  still at most 3. So "k never falls more than 3 below its best" (true for the first 10^6 rounds) is not an invariant
  to aim for; a proof of fact 1 needs an amortized argument, not a bounded-drawdown one.
- **No factor language of the region is closed under the round map.** Take the factors of length n of the real
  region after 10^5 rounds (n = 6, 7, 8, 10: 62, 118, 222, 759 factors), draw random regions of 600 pairs using
  only those factors, and run 40 rounds: new factors appear for every n (for n = 6 the two missing words `100010`
  and `101010` themselves, 89 times in 6·10^5). So the words the real region avoids are kept out by its history,
  not by a local rule, and a region invariant has to be non-local too.
- **No monotone n-gram potential.** No weights w ≤ 0 on the counts c of n-grams (n ≤ 4, 6, 8) make k + w·c
  non-decreasing even over 2,000 to 3,000 consecutive rounds from round 10^4 (linear program infeasible). With
  w ≤ 0 such a potential would have given k ≥ k₀ + w·c₀ for ever, which is fact 1.

Together with the negative cycles of the region-end graph (above) and the spurious loss loops of `streak4.py`, this
says fact 1 is not a local or monotone statement. Fact 2 is the same kind: the depth has an exponential tail
(scale about 150 pairs) and no finite word stops every round, so a proof needs an exact description of the
region (a numeration or a context-free invariant) that is not known.

```sh
gcc -O2 -o /tmp/psim ../c/psim.c && /tmp/psim 10000 1 /tmp/L1e4.txt && /tmp/psim 100000 1 /tmp/L1e5.txt
python3 global22.py closure /tmp/L1e5.txt && python3 global22.py lp /tmp/L1e4.txt 6 3000     # about 2 minutes, needs scipy
KLOG=1 /tmp/rounds 30000000 1 - 0 0 | awk '$1=="K"{k=$3;if(k>m)m=k;if(m-k>d){d=m-k;print d,$2,k}}'   # drawdown 4 at round 1498303
```

## The two global facts, second try: the block's drawdown (23 Dec 2026, brainstorm item 10)

Item 10 asked again for each fact as a monotone quantity. Neither is proved. What is new is a sharper picture of
fact 1 (the block never runs out), a simpler statement of the machine, and exact search tools over all regions.

**The machine as one row of digits** (`digits.py`, checked against the pair moves). Left of the head read the pairs
`0`, `1` as digits 0, 1; right of the head read `a`, `0`, `1` as digits 0, 1, 2 and `b` as a token. Then:

    D (moving left):   1 -> 2, go on;      0 -> 1, turn into E
    E (moving right):  0, 1: pass;         a 2 with x on its left:    1 2 -> 0 0     0 2 -> 2 b       then D, left of the pair
                       the token b with y on its right:   b 0 -> 2 b    b 2 -> 2 1    b b -> 2 1    b 1 -> HALT    then D

A round appends `2 1` at the right end and relaxes until every digit is 0 or 1 again: a one-dimensional
toppling process. No weighted digit sum is conserved by all moves (the linear system for position weights λ^p has
only the trivial solution), so it is not a positional number system.

**The gain/loss sequence has a grammar.** Write G, 0, L for a round that changes the block by +1, 0, -1. Over
3·10^7 rounds from round 1,000 (`fastround.c`, `blockstats.py`): 16,969,367 G, 4,796,099 0, 8,234,533 L, and the
words `L0`, `00`, `LLLL`, `LGLL`, `0GLL` never occur. They do not occur on random regions either (114,000 rounds on
2,000 random regions of 3,000 bits, `digits.py random 2000 60`), so they look like properties of the round map, not
of the orbit. The grammar alone does not bound the loss: the graph of the n-grams that occur (n ≤ 8) has cycles of
negative sum.

**The drawdown has a cliff at 3, and 4 needs a coincidence.** Let f be the number of words the block still loses
before it is back at its present length. Over the 3·10^7 rounds f = 0, 1, 2, 3, 4 on 18,351,805 / 9,274,488 /
2,152,691 / 218,812 / 204 rounds, never 5. (The 7 Dec note counts the fall below the running maximum, which is 4
once; falls of 4 from a lower level are more frequent.) A fall of 3 is one `LLL`. A fall of 4 is two `LLL` with a
net gain of only 2 between them: of the 75,753 gaps between consecutive `LLL`, 68 gain 2, 6 gain 3, and all others
gain 4 or more. A fall of 5 needs two such gaps in a row (about 0.06 expected in this run if they were independent),
and emptying a block of 131 words needs about 64 in a row. The change over w rounds has mean 0.2912 w and standard
deviation about 0.54 √w (w = 100: min +7, mean 29.1, sd 5.4; w = 1,000: min +216, sd 17.0), and its lower tail is
thinner than a normal one (w = 50: min -1, which is 4.1 sd, in 3·10^7 windows).

**No region found loses more than 4 words** (searches over all regions, not the orbit):

- `lazy.c`: exhaustive, each bit of the region chosen both ways when it is first read, following only runs that stay
  below the starting block. With at most 31 bits read (939,073,469 nodes, 3 minutes): the deepest loss is 3, no halt.
  The tree is infinite (a single round can read arbitrarily far through isolated zeros; the open leaves grow by a
  factor 1.36 a bit), so this is not a proof.
- All periodic regions of period up to 16 (3,000 bits, 200 rounds each; this and the next search were one-off
  scripts, not kept): at most 3 losses in a row, drawdown at most 4.
- Annealing 3,000 to 4,000 random bits to minimise the block (300 rounds) or the change over 30 rounds: drawdown 4,
  change -2, no better than random sampling.
- `beam.c` (round by round, 10 new bits a round, 20,000 states kept): never beyond a loss of 3, and after 16 rounds
  every surviving state is back to a loss of 1 or 2.
- From the real fall of 4 after round 1,498,283: the 392 bits the excursion has read force the next six rounds
  (G L G G G L) whatever lies below (`beam.c` with a seed), and 800,000 mutations of the last 700 bits at the peak
  give falls of 0 to 4, never 5.

*26 December: the statement below is false for D = 4, and so is the remark that `LLLL` never occurs; see the main README.*

So fact 1 would follow from a statement about the round map alone: **for every region, the block never falls more
than D words below any earlier value** (D = 4 fits everything above; the orbit has k ≥ 131 from round 400). Then
k minus the largest future loss is the monotone quantity the item asks for. But that potential is not local: the
last 48 bits of the region leave it undetermined for 9,091 of the 550,013 endings seen in 10^6 rounds (64 bits:
1,721 of 884,171), so a finite window cannot carry it and the earlier window methods (`streak4.py`) had to fail. Whether D is
finite is open: the data fit a hard bound and also a fall of 5 about once in 10^9 rounds.

**Fact 2** (no round reads back to the start-up word) got no new handle. For arbitrary regions it is false (a region
of isolated zeros is read to its end in one round), so it has to use what the rounds write, and no closed
description of that is known.

What a proof of the bounded fall would need: an abstraction of the region that survives the rounds without cutting
a window, for instance the left side as the state of a finite automaton read from the far end (found by refinement),
with the right side kept exactly as in `roundsafe.py`.

```sh
gcc -O2 -o /tmp/psim ../c/psim.c && /tmp/psim 1000 1 /tmp/L1e3.txt > /dev/null
gcc -O2 -o /tmp/fastround fastround.c && /tmp/fastround /tmp/L1e3.txt 1000000 -1      # end k=292621 ln=831866, as psim at round 1,001,000
/tmp/fastround /tmp/L1e3.txt 30000000 0 | python3 blockstats.py                       # 2 minutes
python3 digits.py check 300 && python3 digits.py random 2000 60                       # 25 s
gcc -O2 -o /tmp/lazy lazy.c && /tmp/lazy 24 9 | tail -3                               # 1 s; 31 bits: 3 minutes
gcc -O2 -o /tmp/beam beam.c && /tmp/beam 10 20000 16                                  # 15 s
```

## The bounded fall: how much a proof has to remember (23 Dec 2026, follow-up)

Tried: prove "no region makes the block fall more than 4 words" by a finite closed set of abstract states. Not
proved. What the attempt shows:

- **The falls of 4 are one routine.** Of the 68 falls of 4 in 3·10^7 rounds, 65 are the same word
  `0LLL GLGLGGLGLG 0LLL`, 2 are `0LLL GGLG 0LLL` and 1 is `0LLL GLGGLG 0LLL`; 64 of them go on with `GLGGGLGGLG0L`.
  In general `LLL` is preceded by `GLG0` (87%) and followed by `GLGGGL` (61%): the end of the region runs a small
  set of routines, and deep reads choose between them.
- **A window of 64 pairs is enough while rounds read little.** `win.c` keeps the last m pairs of the region and
  the words lost so far, treats everything below the window as free again after each round (so every real run is a
  path of the abstract graph), and follows only states below the starting block. If no round may read more than 8
  pairs below what is known, the graph closes: m = 64 gives 46,005 states and m = 96 gives 2,558,389, both with a
  worst fall of 4. With m = 16, 24, 32 or 48 it does not (false falls of 10 and more, as `streak4.py` found).
- **No fixed window is enough when rounds read deeper.** With 10 new pairs a round and m = 64 the graph has
  2,338,146 states and a fall of 5. That path is not a real region: `guide.c` (exact search, nothing forgotten, forced
  along the path's 30 tails) matches 8 rounds and then no choice of bits continues it. The window forgot pairs that
  the excursion itself had written. Rounds that read more than the budget are cut in both runs (2.5·10^6 and
  4.4·10^8 cuts), so neither run is a proof.

So a proof needs two things the window does not have: it must keep every pair written since the fall began (falls
last up to 30 rounds), and it must treat rounds that read arbitrarily deep symbolically. For the second, the
leftward run of D is a table on the units `0^z 1^m` of the region read from the right (digits as in the section
above, W written left to right):

    z = 1, m ≥ 1:   00 2^(m-1), D goes on            z = 2, m ≥ 2:   2 00b 2^(m-2), D goes on
    z = 3, m ≥ 2:   00 00b 2^(m-2), D goes on        z ≥ 2, m = 1 or z ≥ 4:   the second (fourth) zero becomes 1 and E turns right

and E moving right is `00 -> 00`, `00b 2 -> 1001`, `00b 0 -> 1 (and 00b again)`, `00 2 -> back as 00b`, so a round is
a leftward run to the first turning unit followed by passes to the right that can bounce. Whether these passes
compose to a finite-state map (which would make the bounded fall decidable by automata) is the open step.

```sh
gcc -O2 -o /tmp/win win.c && /tmp/win 64 8 9 | tail -1          # 5 s: closed with 46005 states, worst loss 4
/tmp/win 64 10 9 | grep -v done > /tmp/w10.txt                  # 3.5 minutes, 4 GB: worst loss 5, with the path back
awk '/loss 5 reached/{p=1;next} /^m=/{p=0} p' /tmp/w10.txt | tac > /tmp/path5.txt
gcc -O2 -o /tmp/guide guide.c && /tmp/guide /tmp/path5.txt 10 | tail -1     # not real: deepest match 8 of 30 rounds
```
