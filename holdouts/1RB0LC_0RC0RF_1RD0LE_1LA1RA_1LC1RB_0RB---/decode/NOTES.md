# The growth law of the last block (F09 decode, 14 December 2026)

From the E-events of `py/events.py 2e10` (the README's list n = 13, 159, ..., 40,230). Observed, not proved.

**n' = (7n + c)/5 with c between 696 and 712**, so n' ≈ 1.4·n + 141. The values of c = 5n' − 7n are:

| n | tail at the event | n' | c |
|---|---|---|---|
| 159 | | 363 | 702 |
| 363 | | 649 | 704 |
| 649 | `0^2 1^2` | 1,050 | 707 |
| 1,050 | `0^5 1^2` | 1,612 | 710 |
| 1,612 | `0^5 1^2` | 2,398 | 706 |
| 2,398 | `0^2 1^2` | 3,499 | 709 |
| 3,499 | (none) | 5,039 | 702 |
| 5,039 | `0^5 1^2` | 7,197 | 712 |
| 7,197 | (none) | 10,215 | 696 |
| 10,215 | `(001)^2 1` | 14,443 | 710 |
| 14,443 | (none) | 20,361 | 704 |
| 20,361 | (none) | 28,645 | 698 |
| 28,645 | `0^2 1^2` | 40,230 | 635, then the block froze at 40,231 |

c must be ≡ −7n (mod 5). Within that class it still varies by ±5 to ±10, and neither the tail at the event nor
n mod 5 alone fixes it. The missing state must be in the short tail between events. So this is a map of the
Collatz type, 7/5 with a carried remainder, as the community's "7/5 per sweep" says. Since the event the tail
holds a new level, `(10)^2 (0010)^7`.

Next step: sample at the right-end B-events (14 copies move per event) and write c as a sum over the sweeps of one
event. The remainder of n/14 at each step is the likely missing state.

# Rounds and resets: where the 7/5 comes from (24 December 2026)

Cut the run at one turn per round trip (`c/turns.c` prints the macro moves; a variant that prints the tape at a chosen
turn was used here, see `py/rounds.py`). In the first level the tape, once per round, is

    (1110)^a 0 (0111)^b 01101 B> (0010)^k tail          a + b = 189

**A round** (proved, `lean/Rounds.lean`, `round_0` to `round_6`, for every b, k and every tape on the left): the bar
gives two words from its right part to its left part, a → a + 2 and b → b − 2, and the tail steps through seven forms

    011 → 001 → 0011 → 00011 → 010011 → 000011 → 001111 → 011

with k → k + 1 on the second and on the seventh step. So seven rounds move 14 words of the bar and add 2 to k (the
"14 copies at a time" of the README). A bar of 185 lasts 93 rounds and adds 26 or 27 to k.

**A reset** (proved, `reset_0` to `reset_2`, for every p, q): when the bar is used up (b = 1), the head goes to work
on the block k itself. Written `(1011)^p 100 (0111)^q 0 A> tail`, three steps with tails 11 → 1111 → 11011 → 11 take

    (p, q) → (p + 2, q − 2) → (p + 4, q − 4) → (p + 7, q − 5)

so five old words become seven new ones. At the end the bar is full again (a = 4, b = 185) and the block has
k' ≈ 7k/5 words. Observed resets (k before → after): 28 → 40, 66 → 95, 122 → 170, 197 → 276, 303 → 426, 452 → 634.
The remainder depends on q mod 5 and on the tail at the start of the reset; those end cases are not written as rules
yet.

**After 634** the block stops growing and a second block appears to its right, `(0010)^634 01 (0100)^m tail`. The
next section says what that frozen block does. What decides that a block freezes (634 here, not 452 or 888) is not
decoded.

# Ticks and gates: the frozen blocks (24 December 2026, later)

**Tick.** In a round the head visits the right part of the tape once: it enters in state B with a 1 behind it and
comes back in state C leaving two 1s,

    L 1 B> W   becomes   L C> 1 1 R        (the right part of the next round is 0 R)

and the rest of the round (the bar's half, `bar_pass`) touches one cell of the right part only. So a round is
"bar pass, then tick", and anything that answers ticks can stand on the right. `lean/Tick.lean` (from `py/tick.py`)
proves, for every length and every L: the seven ticks of the counter `(0010)^k tail`, the bar pass with any right
part, and the three rules of a frozen block.

**A frozen block is a one-bit gate.** Write the tape behind the block as a flag cell and a rest: `(0010)^n 0 f X`.

    flag 1:  L 1 B> (0010)^n 0 1 X   becomes   L C> 1 1 010 (0010)^(n-1) 0 0 X          X is not touched
    flag 0:  the head crosses the block (it becomes (1011)^n on the left), the part 0 X gets one tick of its own
             with that on its left, and on the way back the block is restored with the flag at 1

So the part behind a gate gets every second tick, the part behind two gates every fourth, and so on: a binary
counter whose digits are the flags. The crossing in the flag-0 case leaves `(0111)^(n-1) 01101 B>` at the edge, the
same shape as the edge of the bar; a gate is a bar that is used for one round trip only.

**Closure** (`lean/Nest.lean`, written by hand): let `Nest 0` be the counters and `Nest (d+1)` a gate in front of a
`Nest d`. Every member of `Nest d` answers a tick with a member of `Nest d` (`nest_ticker`), and with a right part
from such a set the bar goes on for as many rounds as it has pairs of words (`bar_run`), for any tape further left.
This is all of the run between two "bar used up" events, at any depth.

**When the bar is used up** (observed, not proved; 3·10^9 steps, bar of 189): the gate block next to the bar
becomes the bar and the old bar is parked on the left,

    (1110)^188 0 0111 01101 B> (0010)^634 01 (0100)^14 10011
    111011100 (0111)^187 0110 10 1110 0 (0111)^631 01101 B> (0010)^14 000011

the new bar of 631 runs its 315 rounds against the inner counter (m gains 90), and when it is used up it goes back
to the right as the gate `(0010)^634`, the parked bar takes one round (a = 4, b = 185), and the inner counter is
left in the form `01 (0100)^m 11`, whose next tick is the 7/5 reset of the first level (m: 105 → 146, 250 → 364,
454 → 649, 741 → 1051, ...). The two phases alternate from then on. With no gate (first level) the same event is the
reset above: the counter's own block is the bar for a while, against a right part of two to five cells.

Both halves of this event are now rules for every length (`used_up_in`, `used_up_out` in `lean/Tick.lean`): with
the bar at the left end of the tape, a gate with its flag at 1 behind it and any part R behind the gate,

    0^inf (1110)^a 0 0111 01101 B> (0010)^(n+1) 01 0 R   becomes   0^inf (1110)^(a+1) 11010 (1011)^(n+1) 01 B> 00 R
    (one tick of 0 0 R)
    0^inf (1110)^(a+2) 11010 (1011)^(n+3) 0 C> 1 1 0 R   becomes
          0^inf (1110)^2 0 (0111)^a 0110 10 (1110)^2 0 (0111)^n 01101 B> 0 0 R

# One picture: a driver eats a block, one word a visit (24 December 2026, night)

Read the bar from its left edge. `(1110)^a 0` is a *driver*: each time the head comes back to it, it turns one more
word of the block in front of it into `1110` and sends the head right again. The block in front of it is a gate
like any other, so its flag alternates: one visit clears the flag, the next is handed on to the part behind. That is
the round of the first section (two words of the bar, one tick of the right part), and it is why a gate that the
head has crossed looks like the bar's edge.

When the driver has eaten its block, the words it made are swept back to the right as a block again, and the next
block wakes up with a driver of its own, inside the first. A driver inside a nest does not run by itself: it moves
only when a visit reaches it. The tape late in the run is a stack of such drivers, each waiting for the one outside
it.

**Where a halt can come from.** State F is entered in one place only: the driver's step. In 3·10^9 steps F is
entered 61,224 times, always just after `1110` has been written and always on a 0 that the same step wrote two
moves earlier (`c/fcen.c` counts the cells around every F). The halting transition is
F reading 1, which needs B to read `1 1`. In the driver's step B reads `1 0`. So a halt needs the head to come
back to a driver over a right part that does not start as a block does (`0 1 0 0 0 1 0 ...`). For every nest of
gates around a counter that cannot happen (`nest_ticker`); what is not covered is the short stretch after a block
is used up or rebuilt, where the forms `00 1010 (0010)^n`, `0000 (1000)^n`, `0110 (1000)^n`, `0011 (1000)^n`
appear behind a gate. Those are the forms `py/nestsim.py` does not jump (below).

# Running it by rounds (24 December 2026, night)

`py/blocksim.py` keeps the tape as words with exact repeat counts and moves by sweeps (the 15 rules of
`lean/Rules.lean`, plus sweeps it finds itself and checks on their own cells) and single steps. After every move
its tape equals a direct run's (checked for 5·10^6 steps). `py/nestsim.py` adds two jumps on top: all the rounds of
a bar at once (`bar_run`; each gate's flag is a binary digit, the counter takes ticks seven at a time), and the 7/5
loop. If the innermost part is not a counter, the round jump stops before the first visit that would reach it.

Checks: the run with jumps and the run without pass through the same tape at the same step after each of the
first 88 jumps (to 8.8·10^10 steps); 4,400 jumps on random small tapes (nests up to five gates deep, junk at the core,
random tape on the left) equal a direct run in tape and step count; and the block sizes at 5·10^21 steps (189, 634,
40,230, 8,119, 92,820, 5,890,876, 1,188,870, 19,851,058, 48,010,874, 11,795,336, ...) are those of the README's
list from the earlier macro run, up to the drift it describes.

What still goes slowly: a driver deep in the nest moves one phase per visit that reaches it, and each such visit is
walked move by move (a few hundred moves). The next jump to write is for that cycle (four phases a word).

**Not done:** the driver inside a nest as rules (its four phases), the end cases of the 7/5 loop (which decide when
a new gate is made, as at 634), and a proof that the forms after a used-up block never give B the cells `1 1`.

# The frontier: what lies behind the gates (24 December 2026, afternoon)

The parts that `py/nestsim.py` could not read ("opaque" above) are one object in four phases. Write G(n, f, X) for a
gate of n words with flag f in front of X (`(0010)^n 0` then X for f = 0, `(0010)^n 01` then X without its first
cell for f = 1), C(n, i) for the counter with n words and tail i, and

    F(X)  = 001010 X        the marker
    P0(X) = 00 X            the frontier waiting, three phases
    P1(X) = 011010 X
    P2(X) = 001110 X

X- is X with one word less in its first block, X+ with one more, and X^t is X after t ticks.

**The marker is a ticker** (it answers a visit for every tape on the left, like a gate):

    F(G(n, f, Y))  ->  G(n + 1, 1, F((Y^t)-))     if n + f is even
                       G(n + 2, 0, P0((Y^t)-))    if n + f is odd
        with t = n/2 + 1 (f = 0, rounded down) or (n + 1)/2 (f = 1, rounded down)
        steps: 8 n^2 + (65 n + c)/2 + the steps of the t ticks of Y,   c = 88, 87, 78, 79 for (f, n mod 2) =
        (0,0), (0,1), (1,0), (1,1)

What happens inside that one visit: the gate's block is turned into a bar on the left, the bar runs all its rounds
against Y (that is the t ticks), and what is left of it is put back on the right as a gate one or two words longer.
So the marker moves one gate to the right per visit, and each gate it passes gives half its length in ticks to
everything behind it.

**The waiting phases** are not tickers: the visit that reaches them comes back through the gate in front of them
without setting its flag. Behind a gate of n words with flag 0:

    G(n, 0, P0(X))  ->  G(n, 0, P1(X-))              16 n + 19 steps
    G(n, 0, P1(X))  ->  G(n, 0, P2(X))               16 n + 15 steps
    G(n, 0, P2(X))  ->  G(n, 1, F(((X+)^1)-))        16 n + 20 steps + one tick of X+

(with flag 1 the visit only clears the flag, as for any gate). So after an odd case the frontier needs three more
visits, costs the next block one word, and is a marker again.

**At the counter** the marker runs the counter's own block as a bar against the end of the tape. That is the 7/5
loop of the section "Rounds and resets", and the outcome depends on the block length mod 5. With s = 0, 1, 1, 2, 3,
4, 5 for tails i = 0..6 and n + s = 5 q + r:

    F(C(n, i))  ->  C(7q + 2 - i, 4)                 r = 0
                    C(7q + 4 - i, 1)                 r = 1
                    G(7q + 4 - i, 1, C(1, 0))        r = 2      a new gate, and a new counter behind it
                    C(7q + 6 - i, 3)                 r = 3
                    G(7q + 6 - i, 1, 0001111)        r = 4      a new gate; see below
        steps: (56 n^2 + a_i n + c_i + d_r) / 5,  a = 268, 300, 220, 252, 284, 316, 348,
        c = 355, 499, 239, 275, 283, 443, 555,  d = 0, 16, 20, -28, -188

This is where new levels come from: two of the five residues leave the old counter block behind as a gate.
The form `0001111` lives for three visits: G(n, 0, 0001111) -> G(n, 0, 0111111) -> `(0010)^(n+1) 10011` ->
C(n + 2, 4) (16 (n - 1) + 35, 47 and 16 n + 71 steps). A block with nothing behind it, `(0010)^n` then blank, becomes
C(n, 2) at its first tick (16 (n - 1) + 35 steps).

**Directly in front of the bar** (no gate in between) the same things happen a little faster. The marker's rule is
the same with 16 steps less. P0(X) goes to P2(X-) in one round (3 steps besides the bar's pass), P1(X) to F(X) with
no tick (13 steps less than the pass alone), P2(X) to F(((X+)^1)-) (8 steps less, plus the tick).

**Where these rules come from.** They were read off direct runs on small tapes (a term reader and exact fits of the
step counts over all small cases), not proved (since then the main ones have been proved, see the end of these notes). `python3 py/nestsim.py --selftest N` compares jumps on random small
tapes that contain all of these forms with direct runs, tape and step count: 46,000 cases agreed, each rule used
thousands of times. `--check-frontier SECONDS` runs the real tape with and without the frontier rules and compares
at every jump. Proving them in Lean is the next step; the marker's rule is a composition of rules already in
`lean/Nest.lean` and `lean/Tick.lean` (bar_run, used_up_in, used_up_out) with two or three new sweeps.

**What this does to the picture of the run.** The whole run is one bar at the left end ticking a nest
G G ... F G G ... C. There is nothing else: the "drivers inside the nest" of the section above are the marker
turning one block after another into a bar. Every part of the tape that the run has produced so far is read by
these rules, except a few short forms at the very start.

**What is still open.** A halt needs state B to read `1 1` (section "One picture"). The rules above have side
conditions, blocks of at least 3 words, and the next section shows that the run leaves them.

# Gates run out (24 December 2026, night)

Everything here is computation; the front-only runs use the fitted rules, the small tapes do not.

**The first gates are a system of their own.** A visit carries things to the right only, and it comes back unless
the machine halts. So the first K gates move the same way whatever is behind them, as long as the real run goes on.
`py/cyclerun.py` takes one whole cycle at a time (equal to `nestsim.py` over 900 cycles, tape and step count);
with `--front K` it replaces everything behind the K-th gate by one block that swallows what reaches it. The whole
nest cannot be followed that far: it gains a gate about every five cycles (404 entries after 2,000 cycles).

**Drift.** Gates 1 to 6 are 633, 40231, 8120, 92803, 5890878 and 1188874 words at the first start form. Per cycle the
fourth gains 2/3 of a word and the sixth loses 1/6; the others only go back and forth by a word or two. The sixth is
at 3 words at cycle 7,133,217 and at 2 one cycle later.

**The sixth gate running out** (played by `nestsim.py`, with a long gate and a counter standing in for what is behind
the seventh): 3, 2, 2 or 4, ..., 1 word over twelve cycles, and at cycle 7,133,230 the tape there reads
`(0010)^5890877 000 111 00 (0010)^19851058`: a waiting frontier directly in front of the seventh gate, with one
stray 0. No halt.

The front-only run from the real tape confirms this cycle by cycle (`py/cyclerun.py --front 9`, 7,533,230 cycles as a
long run; its events are in `py/front_gates_events.txt`): the sixth gate is gone at cycle 7,133,230 and there is no
halt. At every start form in between the frontier is on one side of the short gate only, never on both. After that
cycle this run says nothing about the seventh gate any more, only about the five in front.

**Halting nests.** The part behind a gate halts the machine when the head comes over `(0010)^n` and finds `11`, or
`1011`, or for instance `111000100...` or `1001110...`. Such a word arises when used-up gates meet. Example (any B; tried 8 to 200):

    F(G(1,0,P0(G(1,0,P2(G(1,0,G(B,1,C(B,0))))))))  halts at its 8th visit, on (0010)^5 111000100 (0010)^B ...

Of 4,806 nests with up to three gates of 1 to 4 words in front of a tail of 40 words, 117 halt within 150 visits.
Behind the machine's real front (`c/smallnests.c`): 4 of 255 tapes with 3 to 6 gates of 1 to 8 words halt (5e7 or
3e8 steps each); 0 of 191 random ones with one gate of 1 to 4 words between two of 30 to 69. A systematic check
of that last case (gate of m words, flag 0 or 1; in front of it a gate of 40 or 41 words, behind it one of 50 or 51,
flags 0 or 1; at each of the two joints nothing, the marker or a waiting phase; 5e7 steps each): m = 1: 52 of 800
halt; m = 2: 16 of 800; m = 3 and m = 4: 0 of 1,600 (`c/shortgate.c`; 32 of the m = 3 cases, spread over the list, also
ran 3e8 steps without a halt). In all 68 a waiting phase stands at both joints.

**What this means for a proof.** The set of all nests is not closed. What might be: nests in which no two neighbouring
gates are short at the same time and no gate of one or two words has a waiting frontier on both sides. To show: (1) a gate
that runs down from three or more words keeps to the second condition, a finite case check on flags and phases;
(2) short neighbours never occur in this run, which is a statement about the lengths the counter leaves behind, and is
open.

**In Lean now** (24 December, night): the waiting phases and the marker over a gate (`lean/FrontierGate.lean`), the
marker at the counter (`lean/CounterMarker.lean`), and the cycle itself with the statement that a closed set of parts
never halts (`lean/Cycle.lean`). The pieces are generated by `py/frontier.py`.

**Why a waiting frontier should not stand on both sides of a short gate** (an argument, not a proof). Take A | g | B with g
short and A, B long. In the case check every halt has a waiting phase between g and B at the start; with that joint
empty, or with the marker in it, none of the 1,280 starts halted, whatever stood between A and g, down to one word.
Something new can only appear between A and g when a marker crosses A. During that one crossing the part behind A gets
about n/2 visits, n the length of A (`marker_wait_0/1`, `marker_pass_0/1`), and a waiting phase between g and B needs
only three visits to g to leave, four if g's flag is 1 (proved: `waiting_clears_0/1` in `lean/Clears.lean`). So if A has a
dozen words or more, the joint behind g is clear again before the next frontier reaches g. In Lean this is `long_gate_clears`
(`lean/Clears.lean`), for A of at least 10 words. The next section settles the rest of the one-gate case by computation;
open is the case of two short gates side by side.

**What to expect** (heuristic). Two neighbouring gates must both be down to a few words at the same time for the
remaining danger. If their lengths behave like unrelated numbers, the chance for a pair is of the order of one over
the length of the longer one. The lengths grow steadily with depth (4 or more digits from the second gate on, 50
digits by the ninetieth), so the sum of these chances is small. This speaks for a machine that never halts, for no
simple reason; it proves nothing.

# Short gates as a finite graph (24 December 2026, late)

`c/shortgraph.cpp` follows the part `A | short gates | B` between two long gates completely. Every visit is simulated cell
by cell, no fitted rule. Two things make it finite. A run of at least 15 words counts as long and is replaced by 24 or 25
words of the same parity; and what stands behind B is replaced by a fixed counter, since nothing behind B can influence
what is in front of it. Moves: a visit; and, once 12 visits have passed since the last one, the arrival of a marker at A,
which may or may not have lost a word just before. So arrivals may come at the worst moments. Joints, from the
front: 0 nothing, 1 the marker, 2 3 4 the waiting phases `00`, `011010`, `001110`.

**One short gate** (1 to 14 words, all flags and joints; 52,758 situations): the halt can be reached from exactly these
starts (joint in front, words/flag, joint behind), and from no other of the 700:

    1 1/0 2    1 1/1 2    1 1/1 3    1 2/1 2    2 1/0 2    2 1/1 2    2 1/1 3    2 2/1 2    3 1/1 2    4 1/1 2

The same list comes out with 28 or 29 words for a long run, and with arrivals 5, 25 or 50 visits apart. All ten have a
waiting phase behind the gate and one or two words. So a gate that runs down from three or more words between two
long ones is used up without a halt, whatever arrives and when, as long as A and B stay at 15 words or more. (That
replacing a long run by another of the same parity changes nothing is not proved here; the two lengths agreeing is a test.)

**Two short gates** (1 to 3 words each, all flags and joints; 822,863 situations): here 4,168 of 4,500 starts can reach the
halt, and longer gaps do not remove this (gap 40, up to 2 words: 1,774 of 2,000). So no argument that ignores when
the markers arrive can exclude the halt once two neighbours are short together.

**How often.** `c/shortpairs_random.cpp` lets the marker arrive after a random number of visits (12 to 211), from two short
gates with clear joints: 38 of 13,800 trials halted (0.3%), 37 of them among the 10,800 with a gate of one or two
words, 1 among the 3,000 with both gates at three or four. In the real run arrival times are not random; this only
shows the size of the danger.

**What is left** is therefore one statement about lengths: no two neighbouring gates of the real run are ever below 15 words
together (or, if they are, the arrivals miss the bad moments).

# The chain of used-up gates (25 December 2026)

All computation (`py/chain.py`, on the fitted rules of `nestsim.py`); nothing here is proved.

**Exact repetition.** Let w_j be the share of cycles in which the marker, crossing gate j, leaves a waiting frontier behind it
(it does so when words + flag is odd). Such a crossing gives gate j one word and takes one from gate j + 1. So the drift
of gate j is w_j - w_(j-1), in words per cycle. While all front gates are long the lengths repeat exactly up to a
constant change per period. From the first start forms on (change / period, gates 2 to 19):

    0/1 0/1 2/3 0/6 -1/6 0/12 0/24 0/48 0/96 ... 0/49152       (0 from gate 7 on, period doubling each time)

**An event.** When a gate runs out, its two neighbours become one gate (words added, up to a few), so an event costs
two gates. The flags and parities behind it are new, and so are the drifts. After the first event:

    0/1 0/1 2/3 -2/6 0/6 4/12 -4/24 4/48 -8/96 -8/192 32/384 -48/768 ...

**The first five events of the real run** (cycle of the last visit to the short gate; words of the gates 2, 3, 4, ... soon after):

    7,133,237          40231 8120 4.85e6 2.57e7 4.80e7 1.18e7 4.48e9 2.16e9 ...
    84,359,044         40231 8120 1.04e8 3.75e7 4.46e9 2.16e9 4.33e10 ...
    196,970,858        40231 8120 4679136755 2.13e9 4.33e10 3.52e12 7.08e11 ...
    130,111,058,235    40231 8120 4679136755 3.65e12 7.08e11 1.17e12 ...
    2,254,345,572,614  40231 8120 4679136755 6.23e12 ...

No halt in any of them, and no other followed gate below 8,120 words. The gates in front of the growing one stand
still, and that still part has grown: gates 1 to 3 at first, gates 1 to 4 after the third event.

**How far to trust it.** The skipping was tested on the first event, which the cycle-by-cycle run reaches at the same cycle. The
short copies (words equal mod MOD) agree on all five events for K = 14 (MOD 8192, 32768), K = 16 (16384) and K = 18 (32768); K = 16 with
65536 agrees on the first four, where it was still running. They do not agree on the last gate followed, which is
wrong after an event, nor on deep gates when MOD is below about 2^(K-1). The K = 18 run shows a sixth event at 2.04e15, but
there the short gate is the last one followed, so it is not claimed.

**What it means.** (1) A gate can run out only by drifting for a time of about its length, and the lengths grow quickly with depth, so
the events come from the front outwards, ever more rarely. (2) Danger needs a neighbour below 15 words in the same few cycles.
If the lengths then are like unrelated numbers, that chance is about 15 over the neighbour's length, at an event with
neighbours of 10^7 words or more. That is an estimate, not a proof. (3) The doubling itself is proved now
(next section). It explains why the skipping works in every pattern, but not which gates shrink: that is open, together
with the gates newly made at the far end.

# The period doubling, proved (25 December 2026)

`lean/Doubling.lean`. While no gate is short, the marker crosses each gate once per cycle. For gate j and crossing i let
n(i) be its words just before, f(i) its flag, a(i) = (n(i) + f(i)) mod 2 (1: the marker leaves a waiting frontier behind),
and t(i) the visits it gets until crossing i + 1. The gate behind it has m, b, u in the same way. Then

    2 u(i) = t(i) + n(i+1) + a(i+1) - 3 a(i) - 1            visits handed on
    m(i+1) = m(i) + b(i) - a(i+1)                            words
    b(i+1) = m(i+1) + 1 + b(i) + u(i)   mod 2                parity

The first line is where the halves in the rules (every second visit is handed on; a crossing gives about n/2 visits) add up:
the flag f cancels (`visits_next`). So the only thing that is not linear is taking the last bit.

**Why the period doubles.** Let the gate in front repeat with period P: a the same, n and t up to a constant. Then u changes by
a constant s over P as well. Let d(i) be b(i+P) - b(i) mod 2. The two lines for m and b give d(i+2) = d(i+1) + d(i) mod 2: the
Fibonacci numbers mod 2, that is 0 0 0 ... or 1 1 0 1 1 0 ... So d repeats with period 3, whatever s is. If 3 divides P,
then d(i+P) = d(i), so b(i+2P) = b(i): the gate behind repeats with period 2P (`doubling`), and with P itself exactly
when d = 0. If 3 does not divide P, three terms add up to 0 and the period is 3P (`tripling`). Behind a gate of period 1 the
j-th gate therefore repeats with period 3 * 2^j (`all_gates`), and its length after k periods is n + k c
(`after_periods`), which is what the skipping in `py/chain.py` uses. It holds from any starting lengths and flags, so in
every pattern, also after an event.

**What is proved and what is not.** From the recurrence on, everything is a Lean theorem. `visits_next` derives the first line
from the counts in the rules of `FrontierGate.lean`, written there as plain arithmetic. That the blocks of visits of
neighbouring gates interleave as described (a waiting phase is over before the next crossing, which needs long gates) is not
derived in Lean from the tape; `py/doubling_check.py` compares all three lines with the simulator's rules on gates 2 to 23 of the
real front, 6,000 cycles: no mismatch.

**What it does not say.** Over a doubled period two of every three bits are flipped, not all of them, so the drift need not
be 0, and after an event it often is not. A gate loses at most one word per cycle, so one of L words lasts at least about L
cycles. Two neighbours running out together is not excluded by this.

# Which gates shrink, and how fast (25 December 2026)

`c/drifts.cpp` runs the recurrence alone: on the real front (`real py/front_values.txt K`) and from random starts (`random`).
Only the first point is proved; the rest is counting.

**Speed.** Over a period the length of gate j changes by the ones among its own bits b minus the ones among the bits a of the gate
in front (`words_sum`). So its speed is w_j - w_(j-1), w the share of ones. When the period doubles, exactly two of any three
crossings in a row flip over the old period, so among each such six there are 2 to 4 ones (`two_of_three`) and w lies between
1/3 and 2/3. Such a gate behind another such gate therefore changes by at most 1/3 word per cycle.

**Two kinds of pattern.** From the first gate of period 12 on, look at the one crossing in three that does not flip over half a
period. Shifted by a quarter of the period, either all of these flip or none does.

- *Still*: all flip. Then w = 1/2, and all later gates are of the same kind, so their speed is exactly 0.
- *Drifting*: none flips. All later gates are of this kind too, and their speeds look random, with root mean square
  1 / sqrt(period): gate by gate smaller by a factor 1.4. Depending on the gate 34 to 50% shrink, 4 to 32% have speed 0.

Which kind it is, is fixed in front: still when the visits of the last gate of period at most 6 change by an odd number over its period,
drifting when by an even number. 8,400 random starts, about half of each kind; more than 60,000 pairs of neighbours; no exception. In the
real run the first pattern is of the still kind (speed 0 from gate 7 to gate 29, as far as it was run), and the
four after it are of the drifting kind (after the fifth event too few gates are known to tell).

**Some gate always shrinks.** All 6,400 random starts tested for it have a shrinking gate, mostly within the first few. A reason: the
first gate that is not constant has w = 1/3 or 2/3. With 1/3 the constant part in front has w = 1 and that gate shrinks at once; with
2/3 the shares behind it cannot go higher and go down towards 1/2 somewhere, and there a gate shrinks. So the front never comes to
rest: events go on for ever, unless the machine halts. A proof of non-halting by a last, stable pattern is ruled out as far as
this goes.

**How rare are two short neighbours?** (estimate) A shrinking gate of L words and period p lasts about L sqrt(p) cycles, so with lengths that grow
about fivefold per gate the events come from the front outwards. After the fifth event the moving gates have 6e12 words or
more. If a neighbour's length at an event is like a random number below its size, it is under 15 with chance about
15 / 6e12 = 2.5e-12, and the chances of the later events fall about as fast as the lengths grow. The sum is of the order of
1e-11. This takes for granted that the gates newly made at the far end keep growing as they have so far.
