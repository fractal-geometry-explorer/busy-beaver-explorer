# Check of DeepMind's "partial shield" against the hit model (14 December 2026)

Machine 1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD. Claim (google-deepmind/cryptids Hardness.lean, via
notes/deepmind-mapping-blog/DEEPMIND_MAPPING_BLOG.md): an odd-a invariant kills 2 of the 4 halting rules, so the
hazard is about 1e-5 per era. Our model (calib/CALIBRATION.md): 0.256 expected hits per tenfold of passes.

Tests (crun.c's pass/jump code, lines 1-88 of crun/crun.c as base.h; sources here):

1. `t1.c`: synthetic zigzag starts y/Y(a, j, r), a = 1 mod 3, j = 0..6 even, a < 3000. Every start with d = 0 halts
   in the next near pass (fcases case 26), for both a parities and both types; no start with d = +-1, +-2 halts.
   So in our coordinates the halting condition is exactly d = 0, with no extra parity condition.
2. `t2.c`: the real orbit from y(3,0,5), 1e8 passes, starts by type, a mod 2, j/2 mod 2, d mod 4. The shield is real
   in this form: for Y with a odd, d is always odd (d = 0 unreachable in that class), and j/2 is always even.
   But the other classes over-represent d = 0 mod 4, so the pooled share of d = 0 mod 4 is exactly 1/4.
3. `t3.c`: the real orbit, 3e8 passes, share of the class d = 0 mod M relative to uniform, per type:
   M = 2..256 (powers of 2), 3..81 (powers of 3), 5, 7: all 0.998 to 1.002 for y and for Y.

Conclusion: the shield removes one (type, a parity) class but the orbit visits the halting row's residue class at the
uniform rate for every modulus tested, so it does not lower the hazard. Our calibration is empirical on the real
orbit (density near d = 0 is 0.896 x uniform at every scale), so the shield is already inside it. The 1e-5 figure
seems to come from treating the remaining halting condition as a rare residue event; here it is the codimension-1
condition d = 0, about 1/N per start, which is what the orbit shows. The hunt's odds (0.256 per tenfold) stand.
Open caveat unchanged: d = 0 seen 0 times vs 3.3 expected to 4e13 passes (chance 3.7%).
