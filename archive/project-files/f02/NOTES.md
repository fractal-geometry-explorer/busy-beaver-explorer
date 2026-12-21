# F02 working notes (state on 14 Nov 2026, ~08:00 UTC)

Done and merged/handed back: F02-1 (visit law of three PR59-related machines, open), F02-3 (two machines halt,
Lean), F02-4 (explainers), F02-5 (step bounds ~1e24266, computed).

Tools here: gvis.cpp (general visit engine, `gvis MACHINE discover|run SIG|validate`), symg.py (single-form symbolic
rules), symf.py (multi-form rules), fscan.py / lawscan.py (family scans), steps.c (fast in-place abstract pass for the
PR59 law, 161k rounds in 17 min), seg/ (Lean segment proof inputs and oleans), ck/ (checkpoints of the long runs of
the three F02-1 machines; runs stopped near round 788,000, no halt).

lawscan.py result: in F02 only the two solved machines obey the exact PR59 law in some form.
Closest variant ("Z system"), two machines, same abstract two-form system as far as rules were derived:
- m:1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF, forms A,E, signature AE1B (mirrored machine)
- 1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---, forms A,F, signature AF20E/0
  A: 0->1 ; 100->000 A ; 110->000 F ; 111 halt ; 1010->1010 AA ; 10110->00010 AA ; 10111x unresolved at depth 6
  F: 00->10 A ; 10->10 F ; 11 halt ; 010->000 A ; 0110->1010 AA ; 01110->00010 AA
  gvis run of the first (A1B, single form): no halt up to top visit 29,669 in 50 min, counts up to 2^18264.
  Next step: write a dedicated in-place pass like steps.c for this system (count laws for the two forms), run far,
  look for a halt (111 for A, 11 for F); if it halts, adapt VisitLaw/VisitCheck (new inductive system + laws).
Other single-signature systems (gscan.out): the pair 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_{0LD0RE,1RB0RE} (B1C) and
the mirrored pair 1RB---_0LC0RB_1RA1LD_{0RD1LE_1LF0LA_1LB0LE (F1B), 1LE1LF_1LB0LF_0RC0LA (E1B)} share rules pairwise;
gvis runs ~2900 s: no halt, counts to 2^18773.
About 15 multi-form candidates with other rule sets (fscan.py output; rules with unbounded look-ahead like
0100 (100)^k): not analysed.

## Thread 2 (from 14 Nov 2026 08:00 UTC)

New engine `zvis.cpp` (here; `g++ -O2 -o zvis zvis.cpp`): multi-form visits, counts as sparse sums of powers of two,
and a lazy "packet train" (the rear packet moves first, packets of the same form at the same cell merge), so a round is
one pass.  `zvis MACHINE auto 2000000 run MAXTOP MAXSEC [CKFILE CKEVERY]` finds the forms itself (states whose visit,
"head at q in X until first at q-1", always exits in the same state); or `zvis MACHINE AE B run ...`.
On m:1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF it does 30,000 rounds in 224 s, time quadratic in rounds
(gvis: 10,000 rounds in 50 min, cubic).

Z system, complete (mirrored 1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF; states of the mirrored table):
  every state X is a function on streams "head on first cell in X until it leaves on the left" with exit states;
  A and E always exit in B.  Closed system of four length-preserving stream functions:
    A(0S)=1S          A(1S)=P(1 E(S))
    E(00T)=10 A(T)    E(10T)=10 E(T)    E(11T) halts    E(01T)=P(0 F(1T))
    F(10U)=10 A(U)    F(11U)=P(1 F(1U))                 (F only on streams starting with 1)
    P(x0V)=10 E(V)    P(x1V)=00 V                       (P ignores its first cell; P = "B on 0 S")
  Round: tape 0^inf [A] 0 0 S  ->  0 0 S' with S' = 1 0 A(S), S_0 = 0^inf.  Two top visits per round in zvis.
  The twin 1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC--- has the same words S_k at its left-end visits (000 S_k, state E).
  Halting needs 11 under an E visit (or 111 under A).  11 is made when A lands on the 0 of "01".

### Thread 2, later (14 Nov ~11:00 UTC)
- Z machine long run (zvis v1): 100,000 rounds, no halt, 7 rules only, counts to 187,512 bits.
- Token view (in repo README of 1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF, section "The whole run as one counter
  system"): L=1010 doubler, O=000, I=100 digits; A(LW)=L A(A(W)), A(OW)=IW, A(IW)=O A(W).  Defects x=10, 1, z=0:
  A(zW)=1W, A(xOW)=OxW, A(xIW)=LOÊ(W), A(xLW)=L A(A(xW)), A(1W)=OÊ(W); Ê(LW)=LÊ(W), Ê(OW)=1W, Ê(IW)=E0(W);
  E0(OW)=LW, E0(LW)=O A(xW), E0(IW)=O1W.  One defect: no halting case (hand proof).  Halt needs two adjacent defects.
  tokz.py (repo py/): rounds 13..4500 each end with exactly one (front) defect; defect dies by "1 I O -> O L" at ~40%
  of the part behind the leading L's, which is where the settled prefix ends; +4 tokens per round.
  Rest state: odd/even rounds L^m z L^(m-1) ... / L^m x O L^(m-1) ...
  Open: prove the defect always dies (needs control of the irregular digits behind the settled prefix).  All window /
  run-class closures (zcl*.py, rcl.py, sumcps.cpp in /home/user/w, not saved) reach a bad window.
- Twin check: tape of 1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC--- at every 2nd new-left-end visit in E is 00010 S_k (k<=18).
- Screen of all 51 F02 machines with zvis2 (auto forms and each single candidate form, 20 s): only the already known
  machines compress (Z machine; the three F02-1 machines; the pairs 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_{0LD0RE,1RB0RE}
  (B1C) and mirrored 1RB---_0LC0RB_1RA1LD_{0RD1LE_1LF0LA_1LB0LE (F1B), 1LE1LF_1LB0LF_0RC0LA (E1B)}).  The pairs' tapes
  grow to 200,000 cells by top visit ~165 (counts 2^10000): tape itself needs compression, not done.
- PRs 228 and 229 merged (Z pair write-up + zvis in repo; four-machine shared rule set). Z run stopped at 110,000 rounds, no halt.

### Thread 2, proof attempt for the Z pair (14 Nov ~12:00 UTC) -- KEY FINDINGS
(tools: tokz.py token simulator; tokv.py value; tokd*.py statistics; all in this folder)
1. Conserved value v on token streams (verified numerically, 0 violations in 150 rounds, tokv.py):
   aligned: v(L W)=v(W)/2, v(O W)=2v(W), v(I W)=1+2v(W), blank=0.  With a defect: v(xW)=F(W), v(1W)=G(W), v(zW)=G(W)-1,
   F(OW)=2F(W)-1, F(LW)=F(W)/2, F(IW)=(G(W)-1)/2, F(blank)=1; G(OW)=2G(W)-1, G(LW)=(G(W)-1)/2, G(IOW)=v(W)-1,
   G(IIW)=4G(W)-1, G(ILW)=4F(W)+3, G(blank)=1.   Every A-visit adds exactly 1 to v.
   At round start v(S_k) -> 1/15 (error ~2^-m, m=k/2): the far tail is the binary expansion of 1/15 = (I O O O)^n,
   n = k/8 periods (measured), one new period per round at the end.
2. Structure at round start (top frame, bal(d) = #L - #D before d): S = L^m mu L^(m-1) [prefix zone, L-rich,
   bal >= 2m-5, min at offset ~10] [Z = pure digits to the end, |Z| ~ 1.8k, bal(Zstart) = |Z|+1].  len = 4k-12 tokens.
   The defect dies at the first "I O" at the start of Z (within a few tens of tokens), where bal ~ 0.45 len: it has
   2^bal visits there, so death is forced by counting, not luck.
3. Proof plan: (a) conservation; (b) if the defect were alive at round end at depth d, conservation gives
   1 = v(P') - alpha <= sum of weights 2^-bal of digits before d (tiny unless d is in the last ~log2(len) tokens);
   (c) the defect cannot pass two periods I O O O I O O O of the tail alive (type 1 dies at "1 I O"; type x:
   x I O.. -> L O 1.., then dies at next I O); so tail with >= 3 + log2(len)/4 periods before the low-bal end zone
   => defect dies every round.  (d) tail persists: v(S') = 2^-Delta (v(S)+1) + err, Delta=4 on average (pass:
   x->1 conversions +2, 1->x conversions -2, death +2; front +1/round), err <= (number of tokens) * 2^-(min bal up to
   death point).  NEEDS: all digits of the prefix zone have bal >= m - c.  Empirically bal >= 2m-5.  NOT YET PROVED:
   worst-case bookkeeping only gives "bal nondecreasing".  Idea: in the zone with bal large the round acts on the
   prefix as a fixed finite-state transducer Phi (visit counts are divisible by high powers of 2, each defect step
   absorbs one visit and flips the parity of what follows); find a Phi-closed language with relbal >= -c.
4. Refinements of the missing lemma (Z pair), for whoever continues:
   - Tail to maintain can be short: 12 + log2(len) tokens of the 1/15 pattern suffice, so the lemma needed is only
     "every digit before the tail has bal >= C log2 k".
   - bal(d) >= 2m-1 - (#digits of the body before d).  Measured at k=1000: 235 digits in the whole L-rich zone
     (Zstart 2228, 1992 L's), versus 2m-1 = 999.  So it suffices that the L-rich zone holds fewer than k - C log k digits,
     i.e. |Z| >= k + C log k (measured |Z| ~ 1.8k).  |Z| gains 4 per round at the end and loses (travel of the defect
     into Z) + 2 at the front; unproved: a bound on that travel (needs an odd run of I followed by O early in Z).
   - Over two rounds a suffix boundary reached in state x on both passes stagnates (v(W_d) x1), reached once in x and
     once in 1 it grows x4 (the stable zone); F ~ 2^-4, G ~ 2^-2 scalings.
   - During a pass the visit count at the defect is 2^a - c with small c evolving by c -> c/2+1 (hop, c even),
     (c+1)/2 (c odd), 2c (L): the pass is deterministic and independent of m, but not finite-state.
5. W system (4 machines): in 4-cell words 1100 (doubler), 0110 (digit 0), 0010 (digit 1) the rules are the same
   counter: V(0110 W)=0010 W, V(0010 W)=0110 V(W), V(1100 W)=1100 VV(W); other rules = defects.  Tape incompressible by
   runs (19% of cells in runs >= 4 words).  Next step there: complete function system and token/defect rules as for Z.
PR 230 (README write-up of 1-3 and 5) open at the time of writing.

### Third pass on the missing lemma (14 Nov ~18:30 UTC) -- where it stops
- Rigorous-looking facts (hand): passes conserve the number of tokens of a traversed region; D-L of a region changes by
  0 or +-2 per pass (1->x: D+1,L-1; x->1: D-1,L+1); so bal(p) = k-1+L_b(p)-D_b(p) >= k-1-T(p), T(p) = body tokens before p,
  and bal(p) never drops below its value when p left the digit zone Z (distance to the end then).
- Sufficient for "defect dies every round" and for the 1/15 tail: |Z_k| >= k + 2 log2 k + 20 (Z = digit-only end;
  total digits = 2k-6).  |Z| gains 4 per round at the top and loses (digits eaten by the defect before it dies).
- Measured, rounds 40..4000 (tokd6.py): eaten per round is 0 in 2711 rounds, else 2..39, mean 2.2, geometric-looking
  tail (max 39 at round 1808); |Z|/k = 1.76..1.82.
- Why no proof: the eaten amount is the length of the {O, II}* prefix at the bottom of Z, which depends on the low,
  irregular digits of Z (sum of the regular top-bit series minus small numbers from the defect's steps).  Worst case
  it is unbounded; the only provable floor is the regular 1/15 tail, and with that floor the induction loses a
  log2 k per step (tail length <= min bal - log2(#digits), min bal <= |Z|, |Z| >= tail - 8).  In a pure 1/15 tail the
  defect eats exactly 4 per round (skip O O, die at I O), equal to the gain: the borderline case.
  So the lemma needs an average statement about pseudo-random digits (mean eaten 2.2 < 4).  Looks Collatz-like hard.
