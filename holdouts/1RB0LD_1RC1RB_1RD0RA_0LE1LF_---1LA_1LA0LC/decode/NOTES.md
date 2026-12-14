# Runs of length 3 mod 4, with a few defects (F09 decode, 14 December 2026)

Observed in simulation to 2·10^9 steps (no halt). Nothing proved.

    ./leftrec 1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC 2000000000 50 | python3 runs.py 01

At each new left record the tape is runs (01)^k separated by single cells. Over 1,000 samples (every 50th record):

- **k ≡ 3 (mod 4)** for 1,488,907 of 1,493,471 runs (99.7 %). The others: k ≡ 1 in 4,021, ≡ 2 in 297, ≡ 0 in 246.
  Most runs have k = 3. The longer ones (7, 11, 15, 19, 23, 27, ...) are also 3 mod 4.
- **Separators** are `1` in 1,492,261 places, `0` in 1,331, `00` in 268.
- The defects (runs not 3 mod 4, and separators other than `1`) number about 5 per tape out of some 3,000 to
  5,000 runs. They occur at every depth: of the 4,564 defective runs, 1,000 are 20 or more runs from the left end.

So the list is a regular language, ((01)^(4j+3) 1)*, with a sparse gas of defects moving in it. That is the F11
picture (defect sea), not a list of counters. A proof would need the defects' particle table: how a sweep moves
each defect and what two defects do when they meet. The halt needs D to read 0 (`0 D> 0`), which a plain run
3 mod 4 with separator `1` never offers.
