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

**After 634** the block stops growing and a second block appears to its right, `(0010)^634 01 (0100)^m tail`, with its
own three forms per round. The same picture repeats one level up: that is the list of frozen blocks of the README
(189, 633, 40,231, ...). What decides that a block freezes (634 here, not 452 or 888) is not decoded.

**Not done:** the start and end of a reset as rules (7 tails × 5 remainders), the rounds of the second level, the
freezing condition, and a statement of where F could read a 1 in this picture.
