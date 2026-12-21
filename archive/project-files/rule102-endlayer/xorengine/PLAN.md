# Symbolic XOR-word engine for the rule-102 end layer (thread "Prove the rule-102 bulk lemma", from 9 Dec 2026)

Goal: a sound finite invariant of the tails (both tables, `8 1 2$` table first) with no halt.

## Stage 1 (done 9 Dec): stage1.py
G rewritten with each stretch of regular odd groups as a letter word z (s=1,c=0):
  G(z P rest) = pxor(z) . G(P rest)                 if z has an even number of groups (parity of z = 0)
              = pxor(z) minus its last letter . L2(P rest)  if odd, where L2 = the second-slot law with partner 1
(the partner only contributes 1^((a-1)/2), which is exactly what the dropped last s-run carries).
Equal to G on all 1,000,000 BFS tails of machine 3 and of machine 0.

## Facts found on the way (1M tails of machine 3; machine 0 identical counts)
- Abstracted tails (seas merged, last 4 exact, sizes exact to 8) do NOT saturate with depth (sat.py: ~1000 new per depth
  at depth 40); the number of particles grows slowly (max 2 at depth 4-8, 4 at 13-25, 6 at 30+, 7 at 42).
  => the invariant must be a regular language over particle skeletons of unbounded length.
- Skeletons (skl.py, away from the last 4 tokens) look like S? (U S)* U? with units U in {e, 3_0 e, 3_2}.
- Fuses in the middle (fusemid.py) only ever lead into an even group (or 1_5), never into 3_0 or 3_2.
- The stretch right before a middle 3_0/3_2 ends with the group 1 (seaprops.py), with 4 exceptions in 1M.
- Fuse status is 2 bits under passes: with B = odd-position letters, A = pair XORs, one pass maps (A,B) -> (B, pxor A),
  so "fuse" (B=0) and "pre-fuse" (A=0) swap at each pass (lean/Fuse.lean).

## Stage 2 plan
Abstract sea = record: nonempty; first token class; last token class (in particular "= 1"); token-count parity;
flags fuse / pre-fuse. Particles exact up to EX, classes mod 4 above. Skeleton widening: regular language
S? (U S)* U? with the unit-level transfer of G (each unit gets 0, 1, 2, 4.. applications depending on freezes and
doubles to its left). Check closure of the candidate invariant (grammar + R1 "3_0/3_2 preceded by 1" + T->e etc.)
by evaluating the laws on abstract windows of 2-3 units with abstract seas.

## Stage 2b / 4a (9 Dec, later): finite-key graph in C (c/absg.c)
absg.c is a line-by-line port of abs/absgraph2.py (same rounds, node and edge counts on (1,4) and (2,5) to round 13),
about 100x faster, with longrun-style checkpoints (LR_CKPT, state.bin) and MAXNODES/DUMP debugging.
Results: (1,4) fake halts at round 9 ([B0_3 .. 1_3 1_3 3_0 1$] front B0_3 rest [1_0 ..]).
(2,5) and (3,4): no halt, but in round 14 the node count explodes (3k -> 44k in 1,400 evaluations, single G sets of
5,000 nodes). Real tails of machine 3 (1M) have only 7,060 distinct (2,5) keys (realkeys2.py); the abstraction already
creates fake keys from node 52 on. Cause: S (free stretch) forgets everything about stretches, and the ends of
G(S w) then take every shape. Conclusion: finite keys with a free S cannot work; stretches must keep their XOR
structure (stage 3 below).

## Stage 3a (9 Dec, 04:40): c/absg2.c, stretch keys with automaton states
Edges now always carry real class tokens; only the KEY merges a run of regular tokens (outside the last KE, not
directly before 3_0/3_2) into one symbol S_q, q = state of a right-to-left automaton over the stretch's letters
(bit 0 letter count mod 2, bits 1/2 XOR of s at even/odd distance from the right end = carry now and after one pass,
bit 3 all groups 3 mod 4, bits 4/5 letter pairs equal in either alignment); env DFAMASK picks the bits.
Results (STOPHALT, 5 min): mask 0 has fake halts at (2,4) and (2,5) (`4_3 1_0 ..`, `B2_3 1_0 ..` in a first slot);
mask 7 has no halt to round 13 at (2,4) and (2,5) but nodes double per round (98k nodes at (2,5) after 70 s) and
evaluations get slow (G(G(y)) unions of thousands). Checkpoints: state.gz (keys, edges, G sets, reach); deps are
rebuilt on resume by re-evaluating every node.
Long runs (longrun, owner "Prove the rule-102 bulk lemma"):
  1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE----absgraph-F2R5-mask7   (absg2 2 5 4, DFAMASK=7)
  1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE----absgraph-F2R4-mask63  (absg2 2 4 4, DFAMASK=63)
Both stop at the first halt (STOPHALT=1); RESULT file says FIXPOINT / STOPPED.

## 9 Dec, 06:50: verdict on finite keys
Long runs died when the turn ended (this thread's background commands do not survive idle); last checkpoints:
(2,5) mask 7 round 13, 293k nodes, work 198k, 0 halts, 44 unc; (2,4) mask 63 round 12, 109k nodes, 13,919 unc (junk).
Both jobs STOPPED as not converging. Mask 7 with smaller keys ((1,3),(1,4),(1,5),(2,3)) halts falsely.
Patch queued: merge-train/incoming/rule102-absgraph.patch (README section + c/absg2.c, commit e3dfb39b on top of 9a7a8f4d).
Next (stage 4): stretches as GF(2)-linear symbolic words (exact letters near both ends as affine forms over fresh
variables, length mod 2^m, carry = affine form), particles exact, skeleton widened by unit grammar; the sweep acts
linearly, the laws read only end letters. First target: the `8 1 2$` table (machine 3), units {e, 3_0 e, 3_2}.

## 9 Dec, 21:40: stage 4 window measurement
The laws read the class of the group right after a particle. In 1M tails of machine 3 that first group is geometric:
1: 694,817, 3: 301,540, 5: 135,673, 7: 66,798, 9: 32,232, ... (21% are >= 5). Its class mod 4 is the parity of a c-run
of unbounded length, which is NOT a linear function of the letters. So a pure GF(2)-affine window at stretch ends is
not enough: the stretch type needs "s c^k s ..." with k symbolic (k exact below a bound, k mod 2 above), i.e. the
first run of each stretch kept in run-length form, the rest linear. Under a sweep, ones of z become run boundaries of
pxor(z) (group letter-lengths of z = run lengths of pxor(z)), so the first run after a sweep = the first group's
letter length of the old stretch: track (first-group length class, then linear rest). Design this next.
