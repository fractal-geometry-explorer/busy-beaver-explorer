# Long49 port to 1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA--- (thread started 13 Dec 2026)

Renamed (call enters B, returns C): S = 1RB0RC_1LD1RE_0LE0LD_1LC0LD_0RA0RF_1RA---
Long49:                         L = 1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---
Differ in B0 (1LD vs 1LC) and D1 (0LD vs 0LB).

Setup: Coq 8.20.1 via opam (notes/coq-install.md; needs `sudo apt-get update` first). busycoq upstream
(ccz181078/busycoq) BB6 at b9846f0 has verify/Long49.v (compiles in 14 s). Substituting S: admits
init, nested, add_O3, osc_add, small_OQ.

## Key finding: f-letter with two bits
Write f_{b,c} = "b100c". Long49's relays are f_{b,1} ++ "010". In S the c bit also counts:
- e_b = f ++ "10": e0=0100010 e1=1100010 e2=0100110 e3=1100110 (b = low bit + 2*c)
- E_b = f ++ "1010" (= e_b ++ bp): clean quaternary letter, seg 4 1 E E (passes 1 per 4).
- F_b = e_b ++ d0 (12 symbols): 4-state letter, passes 2 at each wrap.
- Nested (Qa) in S: run 2 (0100100 x) (e0 *> y) where run 1 x y   [Long49: d0 *> z, z = insP 1 y].
  So Qa gives E_k *> insP (k/4) y (pending bp when k<4), Long49 gives dig k t insP(2+k/2*2) y.
- o3 = 11001 -> e0 1 = E0-ish end (S), Long49 o3 -> d0 t x4.
- e3 ++ "10" ++ V -> e0 ++ "10" ++ call(V); e3 ++ d1 -> E0 ++ bq.
- bp/bq meeting E: see tools/law.py output (many transient words).

## Tools (tools/)
- acc2.py TM TAPE ROUNDS: exact accelerated round simulator via segment orbits (cycle detection).
- price.py ROUNDSFILE N: Long49 min-price of each round tape (E priced as two digits, F as dd t).
  Result: S max 14.6 over 700 rounds (L: 7..14). Bound 32 in Long49.
- law.py WORDS: find laws  run k (u Y) = v ++ (run|insP|insQ j Y).

## Marker laws through the new letters (13 Dec, from tools/cmp.py; K = calls arriving)
E_n = quad n = b100c1010 (n = b + 2c). F_n = e_n ++ d0 (12 symbols, passes 2 per wrap; behaves as "d d t").
Clean laws (for K above a threshold; below it the marker is stuck inside a transient word):
- Qa_S:   run 2 x y -> insP (k/4) y z -> insQ (2+k) (a0 x) (quad k z)      [Long49: dig k t (insP (2+k/2*2) y)]
- P/E1:   insP (1+k) (E1 x) = t (insP (2k) (d0 x));   P/E3: same with d1
- P/E0:   insP (5+k) (E0 x) = relay k (insQ (3+k/2*2) x)           (K<5: transients)
- P/E2:   insP (3+k) (E2 x) = quad k (insP (k/4) (run 3 x))         (K<3: transients)
- Q/E0:   insQ (6+k) (E0 x) = quad k (insQ (k/4) x)                 (K<6: transients)
- Q/E1:   insQ (4+k) (E1 x) = dig k (insP (k/2) (d0 x));  Q/E3: same with d1
- Q/E2:   insQ (2+k) (E2 x) = F_k (run (1+2(k/4)) x)
- F: P/F1 -> t bp a0 ...; Q/F2 -> long transients ("f followed by 00", the nested shape) for >= 9 calls.
Coq-checked so far (S49laws.v): nested_S, quad4, quad_r0, quad_r1.
Simulation: markers meet E/F only ~20 times in 700 rounds, always with astronomically many calls.
Assessment: a full port needs new Fit constructors (E, F), new Reach rules (about 9), and every Reach/Fit
induction (heights, credits, capacity, reserved, booked, after_absorption, pass_*) re-proved. Multi-day.

## Status 13 Dec (later): S49.v compiles with 6 marked admits
S49.v = Long49.v + quad letter (Fit constructor FE, price qC+bump n+2bump(n/2)+4a, height h-2) +
new Qa law + after_absorption for FE. Admitted: init, add_O3, act_Qa, osc_add, small_OQ, pass_E.

## Blocker: Long49's price calculus does not carry over
1. Coefficient analysis (Cost forms: P non-late 8y<=56p+x, C non-late 8y<=56p+4x+28q+78, P late 4x, C late 16x):
   - P/E0 (P at E0 -> relay + Q) forces E's suffix coefficient alpha >= 4.
   - Qa_S from a non-late Q (first marker, no relay passed yet) then needs the continuing P to have
     coefficient 1 with q=2 pending old visits, i.e. a third "mid" mode in Reach/Cost. With the existing
     late mode the inequality fails by 12a (a = suffix price). From late C it is fine (margin 224-8qC).
   - Empirically the non-late Qa_S case is common: 62 of 746 rounds (tools/qa0.py).
2. The bound itself fails: with E priced as two digits, the Good word x = t d1 a0 a0 u0 (price 30.75)
   has an S successor t t E1 a0 t a1 d1 u0 of price 33.1 > 32 (Long49's own successor is 16.6).
   With qC=6 there are still violations: t t d1 a0 a0 E0 -> 33.5, t t d1 a0 E2 d1 d0 -> 38.75
   (tools/rnd3.py, price.py with QC env var).
3. Starting from Good words that contain E, successors contain further new structures
   (e-letters 0100010.., "1011..", "1001.." words; tools/newtok.py). The orbit itself only shows
   L letters + E (after t t / t d1 / d1 t mostly) + rare F = Z t.
Conclusion: a proof needs a new grammar that restricts where E can occur and a new potential
(constants, maybe an E-specific amortization since P/E1 turns E1 into t d0 the next round).

## Feasibility test (13 Dec, after the blocker) -> parked
Price side looks workable: pricing E = 6+bump n+2bump(n/2)+4a and F = 6+bump+2bump+2a
(price.py with QC=6 QF=6) gave no numeric violation of the 32 bound on ~3,600 sampled Good words
containing E/F (tools/rnd4.py, rnd5.py); orbit max stays 14.6.
Grammar side does not close:
- Successors of words with E/F contain G = Z_n ++ dig (Z_n = b100c100) and fragment words
  (stray "10" parked markers like "10 11010 ...", "00"-prefixed leftovers, e/f shapes).
- Adding G as a letter (tools/clos.py): ~25% of successors still unparseable.
- Words sampled from the orbit's own 50 letter bigrams (tools/bigr.py): only 125/300 successors stay
  inside that bigram set, 69/300 contain unparsed fragments.
So a proof needs a carefully designed, non-local grammar for where E/F/G can sit, plus marker laws
(with low-call transients) for each new letter. Estimated weeks, uncertain. Parked here.
Resume points: S49.v (compiles, 6 admits), NOTES above, tools/.
