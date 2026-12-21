# 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB--- (lead 44): what a change of era hands on (22 Nov 2026, 20:45 UTC)

Checker: holdouts/1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py/handoff.py MACHINE ERAS (exact cell-level run of
every change of era, eras jumped with the chain law). N digits: 100 = 0, 110 = 1, 010 = 2, lowest digit next to the head.

Let d = number of base-3 digits N loses at the change (nw - nw').

R1  N' = floor(N / 3^d) + 1 with nw - d digits.  (Same as the overflows of R in 1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA.)
R2  If d > 0, d is fixed by N alone: reading N from its lowest digit, N = 0^a x 2^b y ... with x in {1,2};
    the change eats exactly 0^a x 2^b y, so d = a + b + 2.  (d = 1 never occurs after the start.)
    This also predicts the distribution: P(d = k | d > 0) = (k-1)(1/3)^(k-2)(2/3)^2 for random digits,
    i.e. 4/9, 8/27, 4/27, ... ; observed 150, 93, 55, ... of 336.
R3  Whether d = 0 or d > 0 is a single bit fixed by the chain: after the carry runs off the right end, the head
    sweeps back left; it reaches cell 0 (the head cell of the last event) in state C exactly when d = 0, and in
    state A exactly when d > 0.  The state is passed word by word through the sweep; no closed form yet
    (no parity of widths, values, word count or S mod 2/3/4 predicts it).

Checked: main machine, 1000 changes (no halt): all except 6 of the first 9 (N of at most 5 digits, where the eaten block runs into
the top of N) follow R1-R3.  1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---, 200 changes: all except 4 of the first 5.
Counts (main, 1000 changes): d = 0: 322, d > 0: 678.

What the chain gets: every word wraps (cells keep their places, one cell per digit flips), and the words are read
again with every separator moved by 2 cells (half a digit); the new Z is the eaten 3d cells of N plus the zeroed
cells of the old low words.  d = 0: two words merge (2 fewer words); d > 0: same count or more.  The new last word
is the old one with one more digit (value 2^k + small).

For 1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA: worth testing R2 (0^a x 2^b y) on your d table; your counts
0:248, 2:256, 3:178, 4:73, 5:35 have the same shape (2:3:4 ratio ~ 4/9 : 8/27 : 4/27 of the d > 0 cases).
