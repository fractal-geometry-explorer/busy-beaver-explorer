# The sweep is a bouncer too (F09 decode, 14 December 2026)

Observed in simulation only.

Write a = `10`. At each visit to the left end in state E, the tape is a^N followed by a list of runs a^k separated by
single cells, `1` (the marker 1^2 0) or `0` (the marker 1 0^2), e.g. at step 277,918:

    a^233 0 a^1 1 a^123 1 a^2 1 a^70 1 a^2 1 a^25 1 a^2 1 a^22 1 a^2 1 a^6 1 a^3 1 a^12 1 a^12 0 a^8 1 a^9 0 a^14 ...

**Three kinds of trip** (`sweeps.c` prints, for each visit, the steps since the last one and how far right the head went):
2-step bounces that add one pair to the left; trips of about 2N steps that reach just past a^N and the first markers
(this is the six-step counter of `py/leftcounter.py`); and, about one visit in four, a full trip to the right end
(5,000 to 7,600 steps near step 2.8·10^5).

**A full trip is itself a bouncer.** Going right, the head does not cross the list in one pass. It swings back by
shrinking amounts. Head positions at the turning points in the trip from step 277,918:
321, 73, 467, 325, 523, 471, 573, 527, 591, 577, 623, 597. After that it crawls, 8 cells right and 6 back (E to B,
then D, 28 steps for each 2 cells net), over long stretches of the field. The crawl stops at each marker, and the
head jumps ahead to the next stretch.

**The field is rewritten, not shifted.** Comparing the last 500 cells before and after a full trip, the best shift
leaves 21 to 93 cells different (shifts tried: −2 to 28). So the sweep changes the list of runs and markers at
every place it crawls over, and the per-sweep map on the list is not a local rule of one run at a time.

Next step: take the crawl (8 right, 6 back) as the unit. Prove it as a symtm rule over a^k, then write how it
ends at each marker type. That should give the map on (run, marker) pairs for one full trip.
