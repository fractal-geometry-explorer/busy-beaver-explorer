# Lead 16 (7 Dec 2026): junk shapes of the three cascade machines

Patch: merge-train/incoming/lead16-junk-shapes.patch (1 commit on main 0fb58ec).

Result: every junk 11 / dirty stop = round's last doubler (reads a B token), j blocks 0a0, stop. Lean (JunkShapes.lean,
all three machines, kernel): stop there iff 2^j <= c < 2^(j+1); harmless iff c = 2^j; j = 1 always harmless (all 82
junk events of the 0LB pair to 15M rounds, all dirty stops of 1RB1LD to 4M rounds). j = 0 never stops.

Margins over 400,000 rounds (pair_400k.txt.gz = c/junkpair.c output; ana.py = py/junkmargin.py):
j=2 min c 8 (rounds 341,090, 375,512; window 4..7), j=3 min 22 (8..15), j=4 52, j=5 120, j=6 248, j=7 504.
c = 2m + delta, m = previous round's count at the B token, delta in [-6, 10] over first 30,000 rounds (pair2.c).

Open: prove c >= 2^(j+1) for tails D A* B + j tokens (j >= 2). Only j = 2 is tight. Needs the gap of
offset2_gap along the whole word (doubler step and phase changes missing), as noted in T23b.
Not done: the margin table for 1RB1LD (different simulator, c/vispl.c in its folder).
