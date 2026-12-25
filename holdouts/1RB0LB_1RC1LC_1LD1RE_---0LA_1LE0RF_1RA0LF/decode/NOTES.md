# Blocks born at the left end (F09 decode, 14 December 2026)

For both twins, `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` (bbchallenge 111009) and `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF` (13552). Observed in simulation to 2·10^9 steps, at every new
left record. Nothing here is proved.

    ./leftrec <machine> 2000000000 1 | python3 periods.py 8 3

This writes each tape as runs of period-8 words (3 or more copies) and literal cells. The block next to the left
end, (10101001)^n in one of its rotations, is not a single counter that sometimes drops, as the README's samples
suggested. What happens is this: the block grows by one word every few left records, and from time to time a
**new block starts at the left end** with n = 3, while the old block stays behind it in the list.

| machine | n of the old block when a new one starts (step) |
|---|---|
| 111009 | 46 (6.6·10^5), 73 (2.1·10^6), 148 (7.1·10^6), 349 (2.8·10^7), 994 (1.7·10^8), 2,476 (1.05·10^9), 34 (1.07·10^9) |
| 13552 | 18 (1.7·10^5), 73 (1.3·10^6), 182 (6.9·10^6), 432 (3.6·10^7), 1,313 (2.9·10^8), 355 (3.2·10^8) |

The block sizes grow by a factor of 1.6 to 3 from one to the next, and the times by a factor of 3 to 8. Old blocks
mostly last: at 2·10^9 steps, the 994 block of 111009 is still there as 986. But not all of them do. In 111009 the
2,476 block is gone by 2·10^9 steps: soon after it was left behind, a short-lived block of 34 started, and the list
then shows the left block of 2,212 directly in front of the 986 block. Between and behind the blocks is a field of
the words `10`, `01`, `0110`, `1001` with short period-8 runs (3 or 4 copies) scattered through it.

The same picture of segments born at the left and then frozen appears in `1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC`
(see its decode notes). There the segments are separated by `10110`.

What starts a new block is now known: a trip left of one of two kinds runs through the old block and rewrites it (see "What a halt needs" in
the README). Open: what decides the kind of trip, and what absorbs a block (the 2,476 case).
