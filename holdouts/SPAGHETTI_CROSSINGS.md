# Crossing counts of the Spaghetti machines on a compressed tape (3 December 2026)

**Question.** busycoq proves `1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD` with a FAR automaton that a generator learns
from crossing histories. That works because each of its round trips crosses every cell boundary at most 36 times, using
only 117 distinct crossing sequences (screen `tools/c/xseq.c`, PR #729). The other 16 holdouts labelled Spaghetti fail
that screen with thousands to hundreds of thousands of sequences. The idea tested here: perhaps the head only crosses
long repeated blocks `(w)^n` over and over, so if each block counts as one symbol, the crossings would become bounded.

**Answer: no.** Compressing the tape barely changes the crossing counts. The repeated crossings do not come from the
head bouncing inside a block. They come from back-and-forth sweeps at every length scale, from about 16 cells up to the
whole tape. When the zig-zags shorter than 256 cells are also merged into one "coarse" head path, the counts drop a lot,
but they still grow with run length. So none of the 16 gives a finite crossing set at any scale tried, and the
crossing-history generator has nothing finite to learn. No automaton proof was attempted.

## What was measured

All runs start from the blank tape. An epoch ends when the head makes a new extreme cell at one end after having been at
least 20 cells away from it (as in `xseq.c`); each table column shows the better of the two ends
(the end with fewer distinct sequences), chosen separately per column. Entries are
`max crossings of one boundary in one epoch / distinct crossing sequences in the second half of the run / how many of
those never occurred in the first half`. A bounded machine shows a small last number (0 for the proved machine).

* **Plain** (`xseq.c`, 10^8 steps): every cell boundary counts.
* **Macro** (`tools/c/xmacro.c MACHINE 1e8 SIDE 12 4 2 200`): at the start of each epoch the tape is parsed into tokens.
  A maximal repetition `(w)^n` with `|w| <= 12` and `n >= 4` becomes one token, and the parse is done twice, so blocks of
  blocks also become one token. Only boundaries between tokens count, and boundaries within 200 cells of either end are
  skipped. Between 60% and 97% of the tape lies inside macro tokens, so the compression is substantial.
* **Coarse path** (`tools/c/xcoarse.c MACHINE 1e8 SIDE 256 200`): the head's motion is cut at turning points with a
  hysteresis of 256 cells, so every zig-zag shorter than 256 cells is absorbed into a single monotone segment. Each
  segment adds one crossing, labelled by its direction and the state at its far end, to every boundary it covers. These
  labels carry less information than the exact crossing sequences, so the distinct counts are not comparable with the
  other two columns; the maximum crossing count is.
* **Sweep length** (`tools/c/sweeplen.c MACHINE 4e8 8`): the run is cut at turning points (hysteresis 8). The columns give
  the sweep-length bin that holds the median, and the one that holds the 90th percentile, of all cell moves in the last
  quarter of the run.

| machine | plain | macro | coarse path (H = 256) | median sweep | 90% sweep |
|---|---|---|---|---|---|
| `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` | 826 / 42488 / 30744 | 296 / 15643 / 13079 | 104 / 127 / 43 | 2^4 | 2^13 |
| `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` | 904 / 262512 / 240953 | 880 / 126883 / 116431 | 122 / 1505 / 1278 | 2^6 | 2^13 |
| `1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF` | 546 / 468439 / 334084 | 546 / 278878 / 200411 | 48 / 52 / 15 | 2^4 | 2^5 |
| `1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE` | 1504 / 225350 / 217733 | 1574 / 95689 / 94349 | 58 / 938 / 754 | 2^4 | 2^5 |
| `1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---` | 306 / 120048 / 87033 | 264 / 80132 / 57983 | 144 / 353 / 178 | 2^14 | 2^14 |
| `1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD` | 36 / 117 / 0 | 36 / 99 / 0 | 2 / 5 / 0 | 2^14 | 2^14 |
| `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` | 412 / 468236 / 432936 | 410 / 286186 / 265004 | 136 / 2613 / 2175 | 2^5 | 2^13 |
| `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` | 3328 / 123813 / 118484 | 3328 / 47497 / 46418 | 166 / 125 / 25 | 2^6 | 2^13 |
| `1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC` | 2380 / 38876 / 35651 | 2380 / 14110 / 12982 | 36 / 530 / 329 | 2^5 | 2^6 |
| `1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC` | 5970 / 41353 / 36803 | 5970 / 10931 / 9646 | 262 / 129 / 40 | 2^5 | 2^6 |
| `1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC` | 2718 / 23206 / 19243 | 2718 / 3169 / 2419 | 1358 / 299 / 41 | 2^6 | 2^14 |
| `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB` | 546 / 182408 / 130962 | 546 / 81251 / 58318 | 152 / 67 / 8 | 2^13 | 2^13 |
| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | 10764 / 31687 / 30074 | 10668 / 12158 / 12027 | 36 / 277 / 211 | 2^13 | 2^13 |
| `1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---` | 1662 / 156057 / 150560 | 580 / 24092 / 18239 | 32 / 27 / 6 | 2^4 | 2^5 |
| `1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA` | 5206 / 87529 / 79941 | 5206 / 13253 / 10774 | 1800 / 900 / 140 | 2^13 | 2^14 |
| `1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA` | 9000 / 46588 / 42470 | 7084 / 9490 / 8534 | 456 / 492 / 331 | 2^13 | 2^14 |
| `1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD` | 586 / 3317 / 2625 | 586 / 999 / 840 | 16 / 6 / 1 | 2^5 | 2^13 |

For comparison, the already proved `1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD` is closed in every column.

## What the numbers say

1. **The macro tokens do not help.** Compared end by end, the maximum crossing count with compression is within 10% of
   the uncompressed one for 29 of the 32 (machine, end) pairs, and the distinct-sequence count falls only by a factor of
   1.2 to 7.7 (part of that is the 200-cell margin). If the crossings were bounces inside blocks, the maximum would have
   collapsed.
2. **The crossings are mostly not whole-tape sweeps either.** A count of traversals between the 1/4 and 3/4 points of
   the tape finds only 32 to 3,800 of them in 4·10^8 steps, against maximum
   crossing counts in the hundreds or thousands per epoch. Most epochs contain no such traversal.
3. **They are zig-zags at many scales.** For 1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF,
   1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE, 1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC,
   1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC and 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---, 90% of all head motion is in
   sweeps shorter than 128 cells, and this stays the same between the first and last quarter of the run: a short zig-zag that
   drifts through the tape, crossing each boundary many times as it passes. The other machines also have a heavy share of
   sweeps of 4,000 to 16,000 cells, with every scale in between present.
4. **Merging the short zig-zags is still not enough.** With the coarse path, the per-epoch maximum falls to between 16 and
   1,800, but it keeps growing with run length. From 10^8 to 10^9 steps it went from 32 to 56
   (1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---), 48 to 98 (1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF), 152 to 460
   (1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB) and 16 to 796 (1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD), and new
   coarse sequences keep appearing.

## Consequence

For these 16 machines, a crossing-history generator like the one in busycoq's `verify/SpaghettiS16FAR.v` would not
close, whether it works on cells, on block tokens, or on a coarse head path. A FAR proof is still possible in principle,
because FAR only needs some regular invariant and not bounded crossings
(`1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF` has a hand-made one). But such a DFA would have to come from understanding
what the drifting zig-zag computes, not from sampling crossing histories. The natural next step at that level is to
treat the short zig-zag as a moving "walker" with a finite internal window and to find its rule, which is the same
problem as the "Chaotic 1dCA-like in bouncer" machines.

# Is there a number law at the zone? (5 December 2026)

**Question.** The proved Spaghetti machine `1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD` has a law at its zone: read the
4-cell tokens `0110`, `0111` as binary digits, and the number `b` at one visit of the right end and the number `a` at
the visit before satisfy `3b = a + m·2^L` (`py/div3.py` in its folder). That law is why so few bits are needed in
busycoq's 348-state FAR proof. The other 14 open Spaghetti machines do not have bounded crossing sequences, but they
might still have such a number law, in another digit code or with another ratio p/q.

**Answer: no such law was found for any of the 14.** A generic fitter, `tools/py/zonelaw/zonelaw.py`, searches digit
codes and affine laws together. Run blind on the proved machine, it finds the known law (b = a/3 in base 2, 117 of
119 visit pairs, code `0110|0111`), so the search is wide enough to have found a law of that kind. On the 14 open
machines it finds none: across all codes and ratios, no law holds for more than 8% of visit pairs, apart from a few
false hits explained below.

## What was searched

* **Snapshots.** The tape at every record-alternation event (`tools/c/turnsnap.c` with a 2^23-cell tape) for
  3·10^8 steps: 24 to 680 visits per machine. Pairs compared: consecutive visits to the left end, consecutive visits
  to the right end, and consecutive visits to either end (half round trips). The last 120 to 150 visits were used.
* **Digit codes.** Fixed width: two or three of the eight most frequent k-cell words for k = 2..6 (2..8 for the first
  pass), read as digits in every order. Run length: `1^j 0` or `0^j 1` read as digit j (also j minus the smallest j),
  in base (largest digit + 1). The zone is the longest stretch that parses, either next to the visited end (within 40
  cells, as in the proved machine) or anywhere on the tape. Periodic stretches at the zone's ends are trimmed, so a
  background like `(0111)^n` is not counted as a zone.
* **Laws.** For each zone pair (a, L digits) → (b, L' digits) in base B, with the most significant digit at either
  end:
  *top digits*, `x' = (p/q)·B^-u·x + m` modulo 1 with `x = a/B^L`, agreeing to at least 12 digits; and
  *low digits*, `q·b ≡ p·a·B^t` modulo B^12 (B-adic). Here 1 ≤ p, q ≤ 16 and −3 ≤ u, t ≤ 3. Identity laws (the
  digits compared did not change) and ratios that are powers of B are discarded.

## Results

| machine | best law found (share of pairs) | how much each end grows per visit (`endgrowth.py`) |
|---|---|---|
| 1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA | none (≤ 2%) | right end: multiples of 8, locked into growths of 48 and 208 cells in turn; left: irregular (3 to 99) |
| 1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA | none (≤ 3%) | left: multiples of 12; right: multiples of 3 |
| 1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD--- | none (≤ 6%) | right: multiples of 4; left: irregular |
| 1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD | none (≤ 3%); the 26-33% hits are false (see below) | right: multiples of 10; left: multiples of 3 |
| 1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF | none (≤ 3%); 17-33% hits on 6-29 pairs are false | right: multiples of 4; left: irregular |
| 1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC | none (≤ 6% at one end; a 49% half-trip hit is a recoding of an untouched stretch, see below) | right: multiples of 14; left: irregular |
| 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC | none (≤ 8% on 12-13 pairs; 20% on 5 pairs) | irregular; only 14 visits per end |
| 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC | none (≤ 12% on 8-9 pairs; 40% on 5 pairs) | irregular; 11 visits per end (left growth 1,065 three times) |
| 1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB | none (≤ 4%); a 71% hit on 7 pairs is false | left (the unary counter): multiples of 4; right: irregular |
| 1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA | none (≤ 11%) | right: even; left: irregular |
| 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB--- | none (≤ 7%) | left: 10, 20, 30, 40 or 60 cells; right: multiples of 128 |
| 1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA | none (≤ 12% on 16-18 pairs; 33% on 6 pairs) | irregular; 16 visits per end |
| 1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA | none (≤ 20%, 5-6 pairs only) | irregular; 9 visits per end |
| 1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD | none (≤ 29%, 7 pairs only) | irregular; 11 visits per end |

**The false hits.** Wherever a law seems to hold for 17-71% of pairs, several unrelated ratios (for example 1/36,
1/63 and 1/90) score exactly the same share. In those cases the 20 leading digits of the zone take only 3 to 13
different values over 120 visits (a background run that the trimming did not remove), so any ratio fits the pairs where
the leading digits repeat. A real law, as on the proved machine, holds for one ratio and nearly all pairs. On
1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC, half round trips show b = 5a going one way and b = a/5 going back (49% of
pairs each, run-length code in base 2): the same untouched stretch is written in two phases at the two ends, and the
identity holds between visits to the same end, so it is a change of code, not a law.

**The growth table.** On 9 of the 14 machines, one end always grows by a multiple of a fixed period P (4, 8, 10, 12,
14 or 128 cells): that end is a periodic background, and each visit appends a whole number n of periods. The sequence
of n is not a function of the previous n on any of them (`endgrowth.py` prints the conflicts), so it is not a
counter with a simple rule either; it is decided by the chaotic part of the tape. The exception is the right end of
1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA, which alternates exactly between 6 and 26 periods of 8 cells over the
last 100 visits: that end is a regular bouncer, and the chaos is all at the left.

## Consequence

An S16-style shortcut (a number whose top or low digits suffice) is not available for these machines in any code
of these simple kinds. That fits the crossing-sequence result above: a ratio law with small p and q would make each
round trip a finite transducer on the digits, and these round trips are not. The remaining options are those named
above (a walker rule for the drifting zig-zag) or machine-specific decodes such as the run-length list maps of
1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC and 1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---. The search can be repeated
with larger codes or ratios (`--kmax`, and the 16 in `score_code`); a ratio up to 16 with codes up to 6 cells took
about 7 minutes for all 14 machines on 4 cores.

Reproduce (about 10 minutes):

```
gcc -O2 -o turnsnap tools/c/turnsnap.c        # first change W to (1<<23)
./turnsnap MACHINE 300000000 > snaps.txt
python3 tools/py/zonelaw/zonelaw.py snaps.txt --kmax 6 --last 120              # next to each end
python3 tools/py/zonelaw/zonelaw.py snaps.txt --kmax 6 --last 120 --anywhere   # anywhere on the tape
python3 tools/py/zonelaw/zonelaw.py snaps.txt --kmax 6 --last 150 --side all --anywhere   # half round trips
python3 tools/py/zonelaw/endgrowth.py snaps.txt
```
