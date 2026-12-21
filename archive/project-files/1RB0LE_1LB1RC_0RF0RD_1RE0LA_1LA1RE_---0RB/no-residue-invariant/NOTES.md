# Lead item 5 (leads-50-20261206): 2-adic invariant of G. Result: negative

The run from P(5) reaches, for every tested modulus N, an argument x+4 that is congruent mod N to a power of 2,
so no set of residue classes mod N can separate the run from the halt.

- `args`: 10,858 moduli, every N ≤ 65,535 dividing lcm(1..100)·2^30. Data: 690 rounds, 248,045 distinct residues.
- `odd`: the test with a condition on the odd part. x+4 = u·2^a halts iff a ≥ h(u), where the tower of sub-calls
  depends on u alone. 907 of the odd u < 4000 halt (h(9) = h(17) = h(21) = 1, h(7) = 2, h(3) = 4, h(11) = 16, ...).
  For all 1,876 odd N < 20,000 dividing the lcm, some reachable (u mod N, a) matches a halting (u_h, a ≥ h).
- The 2-adic valuations of new arguments look geometric (P(a) ≈ 2^-(a+1)), and odd parts are uniform mod 64 and
  mod small odd m. The obstacle is size: halts need small odd parts.
- Patch: merge-train/incoming/g-no-residue-invariant.patch. To reproduce: `python3 gresidue.py` (about 1 minute).
