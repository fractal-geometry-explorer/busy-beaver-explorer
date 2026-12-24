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
step counts over all small cases), not proved. `python3 py/nestsim.py --selftest N` compares jumps on random small
tapes that contain all of these forms with direct runs, tape and step count: 46,000 cases agreed, each rule used
thousands of times. `--check-frontier SECONDS` runs the real tape with and without the frontier rules and compares
at every jump. Proving them in Lean is the next step; the marker's rule is a composition of rules already in
`lean/Nest.lean` and `lean/Tick.lean` (bar_run, used_up_in, used_up_out) with two or three new sweeps.

**What this does to the picture of the run.** The whole run is one bar at the left end ticking a nest
G G ... F G G ... C. There is nothing else: the "drivers inside the nest" of the section above are the marker
turning one block after another into a bar. Every part of the tape that the run has produced so far is read by
these rules, except a few short forms at the very start.

**What is still open.** A halt needs state B to read `1 1` (section "One picture"). Whether the rules above ever
produce that is now a question about a finite list of rules on terms G, F, P, C, and not about the tape: the next
step is to list every form that can stand in front of a bar or a gate and check the list is closed (the rules above
have side conditions, blocks of at least 3 words, and the cases with shorter blocks are still walked step by step).
