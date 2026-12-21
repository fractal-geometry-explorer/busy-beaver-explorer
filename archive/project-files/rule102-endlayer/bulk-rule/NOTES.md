# Bulk-side rule for the rule-102 end layers (brainstorm-20-dec08 item 4), 8 Dec 2026

Thread "Prove a bulk rule for rule-102 end layers". Machine tested: 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---
(endlaws.FastModel; same model for all six, see rule102-endlayer-six.patch). Repo patch:
merge-train/incoming/rule102-bulk-rule.patch (Fuse.lean, py/bulkrule.py, README section "What the bulk has to
deliver", 2 claims, pages, recent.d).

## Results
1. Real parity bits are fair coins (realseq.py, 10^9 steps: 129 of 248 tails seen with both bits; 2$: 410/487).
   So any proof must cover every parity input (the endlaws bfs system).
2. Pascal depth -> fuse length. Letters z (s=1). Fuse (all groups 3 mod 4) <=> odd-position letters all c.
   Write B = odds(z), A = pairwise XOR. One pass (pxor c): A' = B, B' = pxor c A. Two passes: B'' = pxor d B.
   Proved in Lean (lean/Fuse.lean, kernel). Fuse length behind e=2 mod 4 is geometric (34175,12878,6083,...,8),
   so the measure does not bound fuses (sq.py checks; bulkrule.py fuses).
3. Life of a touching 1: while it lives the stretch left of it gets no pass (a pass kills it), so it changes only
   from the left (payouts, fuses). Birth windows (all 148 tails with 1_0 in 300k BFS): 5 3 5 1 1_0 1$,
   3 7 1 1 1_0 1$, 9 3 5 1 1_0 1$, 3 3 5 1 1_0 1$, 1 3 1 1 1_0 1$, 3 3 1 1 1_0 1$.
   The left side of every 1_0 in BFS is: front stuff (an even, 3_0 e, 3_2) then regular groups only (births.py).
4. Doom search (left sides x window, all parity sequences, D round trips):
   - classify 8 4 (no restriction, sizes 1..9): 2,856 / 193,260 doomed, every one has 3_0 followed by non-even
     or even followed by 3_2.
   - local rules (T->even, S->odd, S after 1, no eee), L=5, D=8: 0 / 872,448 doomed (repo script); without the eee rule 192 doomed (C_L5.txt).
   - On generic (non-birth) windows with closer evens, more patterns doom (e.g. 2 1 2 1 2 5 1 1_0 1$, several evens
     within 5 tokens; life5_L5_D8.txt): whack-a-mole, so the birth window matters.
5. Global facts in 300k BFS tails: even directly before 3_2: never. 3_0 then odd: 8,102 tails (68 away from both
   ends), so "T -> even" is only a near-1_0 rule.
6. Inductiveness (ind.py): random interior tails obeying eS,S1,Te,So: one round trip breaks Te (adjacent evens
   `4 4 -> 3_0 3`), So (`e 1 4 -> 1 3_2 4`), S1 (`e 1 3_2 -> 3_2 3_2`) in ~19% of images; eS never broken there.

## Next
- Prove "no even directly before 3_2" as an invariant with the right side conditions (it never failed); find the
  minimal context set that makes it inductive (start from ind.py with RULES=eS plus guarded S1).
- Then the near-1_0 rule: at birth the left side is regular groups after a front cluster; show payouts/fuses
  during the 1_0's life (<= 5 round trips in BFS) cannot create `3_0 odd` next to the window.
- Port bulkrule.py search to C to push L to 6-7.

## 8 Dec, later: "no even before 3_2" alone is not inductive (ind2.py)
- With eS plus a guarded S1 (S after an odd o != 1 only if o is not preceded by an even or 3_0), random tails over
  {odd, even, 3_0, 3_2}: 360 eS breaks in 60k images, all from tails with junk near the front (`3_2 3_0 3_0`,
  `3_2 2 3_0`), e.g. `3_2 2 3_0 2 5 5 4$ -> 6 3_2 1 1 3_2 1 6 2$`. So eS needs the interior grammar near particles
  as context (T -> even, S -> odd at least), i.e. the same joint-closure problem as before, but now only for a
  handful of rules instead of 5-grams. Next: CEGAR with exactly {eS, Te, So, S1, eee} plus the front/end exceptions
  seen in BFS, in C, sampling only tails whose front is a single cluster (as in births.py).
- Patch queued: merge-train/incoming/rule102-bulk-rule.patch (branch claude/project-thread-wayqz6, commit c7d23a31,
  not pushed).

## 9 Dec: halting needs a collision (thread "Prove the rule-102 bulk lemma"; scripts in dec09/, repo py/collisions.py)
Patch: merge-train/incoming/rule102-collisions.patch (commit 9a7a8f4d on main 6275d2ed, branch claude/project-thread-3xblng, not pushed).
- Lives (life3.py, 1M BFS): a 1_0 lives <= 4 round trips; tails with 1_0 = one front particle (rarely 2-3) + 0..16 odd
  groups + window 3 5 1 1_0 1$ / 7 1 1 1_0 1$ / 3 1 1 1_0 1$.
- Sea independence: one particle + ANY sea (0-4 groups of 1,3,5,7) + window: 0 doomed (12,276; D=8).
- Two particles, seas <= 2 groups: 205/95,256 doomed, exactly "even (or front 3_0, which makes an even from the next
  group) sees a 3_0 through a fuse, then <= `3` before the window" (criterion2 in collisions.py agrees on all 95,256).
  Machine 3 (the `8 1 2$` table): 0 doomed -> the e-meets-3_0 route does not halt there.
- Three particles, seas <= 1 group: 3,943/162,000 doomed (m3: 277), all with a 3_0 not directly before an even; 0 of
  99,750 T->e left sides doomed. "No even before 3_2" not needed at this size. R* ("3_0-odd right after a 1") is NOT
  enough: 2 1 2 1 3_0 3 5 1 1_0 1$ dooms (via 3_2 3_0 -> fresh 1_0 mid -> 3_2 1_0 halts).
- Law-instance census (front class x next class, nested doubles included): 213 instances on 1M tails (m3: 211), laws = G
  on all. Every halting path (4,148 m0, 277 m3) first uses an instance outside the census = a collision:
  e meets 3_0 (-> 2_0, uncovered), 3_0 1 3_0 (-> 1_5 3_0), 3_0 3_0, e 1 e 1 3_0 (-> 3_2 3_0 -> mid 1_0), e 3_2.
- Phase bookkeeping (ph*.py): cell length mod 4 per token (odd 0, even 2, 3_0 1, 3_2 3); interior 3_0/3_2 start at prefix
  phase 0, odds at 2/3 -- not pursued.
- Negative: sea abstraction with S = NONEMPTY run, T=0 around particles, last KE tokens exact (sea2_nonempty.py, env KE):
  KE=3,4,5: no halt by round 14-16 but x1.5/round growth; even-touching junk (2_0, 4_0, B0_0) appears round 12-16.
  With possibly-empty S (original sea.py + KE) junk at round ~15 via `S 3_0 2 S 1 4 1 2$` with S empty.
- Next: (a) prove "no collision away from the end" as an invariant; the collisions are adjacency events, but they can
  happen inside nested doubles, so the invariant must talk about fuses (Fuse.lean) between particles; (b) the m3 table
  needs fewer collisions excluded (e-meets-3_0 is harmless there) -- maybe prove that table first.

## 9 Dec, later: refining the arbitrary-sea abstraction on the `8 1 2$` table (machine 3, 1RB0LE_1RC0RE_...)
Tools in dec09/: sea3.py (+absintx.py) = sea2 (nonempty S, T=0, last KE exact) plus env EX (sizes exact up to EX),
KF (first KF tokens exact, also inside G results), the token before every 3_0/3_2 kept exact; NONORM=1 = no merging
inside G results. spur.py / spur2.py compare abstract tails with the 1M real tails of machine 3 (seen3_1M not copied;
regenerate with endlaws.bfs).
- Trigram CEGAR (cegar.py): the real trigram set (away from the last 4 tokens) is far from inductive on random words
  (dozens of violating trigrams, mostly `e e` payouts at the front making `3_0 odd`); n-grams stay a dead end.
- Refinement loop, first fake steps found and fixed:
  1. KE=4, plain S: skeletons all real to round 12; at 15 `3_2 S 3_2 1 3_0 1$ -> e 3_0 e ...` (fake): the payout head
     `1 3_0` was merged into S, and heads(S 3_0) allowed S = one token. Fix: keep the partner before 3_0/3_2 exact.
     Then clean to round 17, even-touching junk at 18, growth x1.6/round.
  2. Next fake: `S 2 1 3_0 2 ...` with the 2 in a FIRST slot (real `e 1 3_0` only behind a freezing 3_0 or in a second
     slot): S carries no length parity.  Not fixed (needs S_even/S_odd).
  3. G(3_2 1 3_0 1$) (exact input!) gets 8 abstract images instead of 1: sizes > 4 are classes and the 1s written inside
     a double are merged into S, so the head a+1 of the double is blurred. EX=8 does not fix it; NONORM=1 fixes it but
     does not terminate (round 11 > 20 min); KF=2 runs (x1.8/round, 9,224 tails at round 14), KF=3 explodes
     (10,036 at round 13, x3.6).
- Conclusion: the precision a double needs (exact head of G(G(y))) and the precision that keeps the state space finite
  pull in opposite directions; every fix so far trades one leak for growth. A finite abstraction probably has to
  represent "the image of a sea" (rule-102 structure: pairs -> 1^k (b+2)) rather than "any sea".

## 9 Dec, 03:xx: groundwork for "stretches as images of earlier stretches" (machine 3 table)
Facts the rebuild would rest on (letters s=1, c=0; an odd group 2k+1 = s c^k):
- A sweep over a stretch is the running XOR with a carry in; the carry out (parity of the number of s = parity of the
  number of groups) is exactly the first/second-slot bit of the particle after the stretch. So slot parity is linear.
- A payout run 1^j = s^j; its images are Pascal rows: pxor(1^j) = (10)^.. = `3 3 3 ..` (a fuse), pxor^2 = `1 5 1 5 ..`,
  periodic with period 2^m after < 2^m sweeps. This is how fuses arise.
- But real stretches between two particles are mostly NOT single Pascal rows (pascal.py, 1M tails of machine 3, middle
  stretches of >= 4 letters: 8,404 rows or complemented rows, 72,628 other, the share of rows falling with length), and
  short middle stretches do not take every content (free.py: between two evens often only `1 1`), but the 1M sample is
  too thin to test freeness of long ones.
So a faithful model needs stretches as GF(2)-linear symbolic words: exact near particles, free bits elsewhere, with
the sweep acting linearly (carry = slot bit) and the laws reading only a few letters at each end of a stretch.
The letters at the far end of a stretch after k sweeps are sums over the whole stretch (binomial coefficients mod 2,
depending on the length mod 2^m), so the state must carry the length mod 2^m and linear relations between the
end-letters of consecutive stretches. Not built: estimated several days, best in C.
