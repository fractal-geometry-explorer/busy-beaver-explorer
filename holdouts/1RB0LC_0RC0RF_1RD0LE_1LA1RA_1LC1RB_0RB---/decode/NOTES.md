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
