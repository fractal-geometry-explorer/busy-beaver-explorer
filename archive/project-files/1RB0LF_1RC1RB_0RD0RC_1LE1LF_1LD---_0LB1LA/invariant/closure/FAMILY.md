# The excluded family of word endings (1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA)

Tape at a sweep start: `w 1^K 0^Z`, where w is the counter word. The halt needs B to read `0 1^m 00` with m odd.
Earlier result (NOTES.md): a halt is possible only if the end-of-phase countdown reaches K = 0, 1 or 3.

## Named family
These are the words the real run never produces, and from which the bad outcomes come:
1. any word containing a lone 1 (a run of exactly one 1);
2. any word ending in 1;
3. "out-of-step" endings: the trailing zeros e do not match the phase class.

## The language J (cand2.py, jdfa)
- There is no run of exactly one 1.
- For trailing zeros e:
  - J_1 needs e >= 2 and e mod 4 in {2,3}.
  - J_2 needs e >= 3 and e mod 4 in {3,0}.
- Leading zeros are allowed.

## Proven by automata (ng2.py / full.py / full2.py; T=16, MOD=8)
- J is closed under every sweep within a phase, for (B1|B2) x Z in {E1,E5,E9,B1}.
- J is closed through the exact countdown steps K = 10, 9, 6, 5.
- Check by simulation (jsim.py): 600 random J words over 180,000 sweeps. None left J or fell out of step.

## Remaining gap: the K = 2 phase change
J is NOT closed at the phase change. Counterexample: 11001111000 -> `1^2 0^2 1^4 0^2`, which is out of step.
Phase-change words from the real run (b = the last run of ones):
- e = 4 with b mod 4 in {0,2,3};
- e = 3 only with b = 2 mod 4;
- occasionally e = 7 or 8.

Learned languages (learn.py, learn2.py) use the last 3 or first 3 runs and K mod 8. They accept all 4,055 sampled real words, but they are not closed: short words such as 11011001100 escape.

## Next step
Add the coupling rule between b and e (e = 3 only if b = 2 mod 4) to J, together with a minimum length or a required prefix, then re-run full2.py on the phase change.

## Update 2026-12-04 ~22:30Z: linking rule and phase-change re-check (full3-6.py, zrule.py)
- The linking rule "e = 3 only if the last run of ones b = 2 mod 4" is FALSE as a general rule for J_2.
  It rejects 263 of 553 sampled real J_2 words. It holds only for words at the exact K = 2 phase change.
  full6.py applies it only to the K = 2 language, but closure still fails.
- New true facts about real words (all 1,107 sampled):
  - The last inner zero run is never a lone 0.
  - No two lone-0 runs are separated by a single run of ones.
  The zrule.py DFA encodes both, and J ∩ zrule accepts every sampled real word.
- Minimum length or minimum number of one-runs does not help:
  - Padding with zeros is meaningless.
  - With at least 3 or 6 one-runs, the escapes are (11 0)^n-type words.
  - With zrule added, the escape is 11011001100.
- Why: short words collapse. With K = 1 mod 4, the sweep sends 11011001100 to 1^4 0^8, because the ones merge into the block.
  With K = 2 mod 4 it goes to 1^2 0 1^2 0^2 1^2 0, a word ending in a lone 0, so it leaves J.
  Real words also stay short: 3-11 one-runs and 18-147 cells in the samples. So no minimum-size rule separates them.
- Conclusion: J plus zrule names the family correctly, but it is not an inductive invariant.
  A closed language must exclude collapsing short words by their exact structure, not their size.
  The remaining options:
  (a) Get the stuck set from the gfp job with the new start sets J ∩ zrule. This should converge much faster than the full run.
  (b) Enumerate the short words (few one-runs) exactly and treat them as a finite exception list.

## Update 2026-12-04 ~23:00Z: seeded fixed point (job ...-seeded-sweep-gfp, gfprun2.py): STOPPED, seed invalid
- I seeded the fixed-point job with J ∩ zrule on 66 of 498 tags (K = 1,2 mod 4, Z = 1 mod 4) and ALL elsewhere.
  It ran 5 rounds: the largest automaton went 165 → 342 → 556 → 915 → 1358 states, all growth in unseeded tags.
- After round 4 it rejected real configurations: 6 of 10 real words at the K = 2 phase change were still accepted, and some were not.
- Cause: I traced the real run exactly through 14 phases (53,761 sweeps). The run leaves J ∩ zrule in 26 sweeps, all in the first 1-4 sweeps after a phase change (phases 6, 9, 10, 12, 13).
  Example, phase 6 start, K = 2 mod 8, Z = 1: 1^2 0^2 1^2 0^7 1^3 0^6. Its ending 0^6 is out of step for K = 2 mod 4.
  The earlier word sample (every 97th sweep) missed all 26.
- So the family describes the steady state within a phase. It is NOT an invariant of the real run.
  Any seed built from it removes real configurations, so a fixed point from it cannot prove non-halting.
- A usable seed would have to cover the post-phase-change transient. That needs either a "sweeps since phase change" counter in the tag, or J widened by the transient words (pre-images of J over the first few sweeps).

## Update 2026-12-05 ~00:00Z: sweeps-since-phase-change counter (gfpc.py, gfprunc.py, gfprunr.py, realcheck.py)
- Exact trace over 17 phases: the lone-0 rules (zrule) are false in general; the real run breaks them up to 25 sweeps into a phase, so they were dropped.
  J alone fails only at sweeps 0 and 1 after a phase change, from phase 5 on.
- Tags now carry c = sweeps since the last phase change, capped at 2: 537 tags.
  The seed is J on c=2 tags with K = 1,2 mod 4 and Z = 1 mod 4, and ALL elsewhere.
  The real run from phase 5 lies inside the seed (215,135 sweeps checked) and visits only 19 tags (stable through phase 16).
- Job ...-phasecount-sweep-gfp (full, 537 tags):
  - The seeded tags stay small (at most 17 states). The growth is in tags with Z != 1 mod 4 or c < 2, which the real run never visits.
  - Largest automaton: 154 -> 247 -> 490 -> 830 states. Round time is now about 12 min.
  - The real run is still fully inside after round 4.
- Restricted variant (gfprunr.py: only the 19 visited tags, every other tag EMPTY): it shrank slowly for 16 rounds and then cut real configurations, so I killed it. There were two root causes:
  (a) Phase 5, c=1: the abstract successor set includes tags the real run never visits. It is fine if those tags are ALL, so this is only a restriction artefact.
  (b) Phase 8, K = 17 just above the exact range T = 16, tag (B1,B5,2): the config is rejected even with every other tag ALL.
      Its real successor has K = 14 (exact). Some abstract successor of the big-K class lands in a visited tag whose current set rejects the word.
      This is the T-boundary crossing at the end of every phase, and the full job may hit the same cut later.

## Update 2026-12-05 ~01:10Z: job ...-phasecount-sweep-gfp stopped as diverging
- Largest automaton over rounds 0-5: 154 -> 247 -> 490 -> 830 -> 1322 -> 2014. That is a steady growth of about 1.55x per round, and 207-217 classes still change each round.
  The time per round went from 7 min to 9-17 min.
- The real run (phases 5-11) is still fully inside at round 5. The seeded J classes stay small.
- So adding the counter fixes the seed, but the fixed point still diverges in the classes the real run never visits (Z != 1 mod 4, or c < 2).
- Candidate fixes, not tried yet:
  (1) Widen the exact range T past 17 so the end-of-phase step from K = 17 to 14 is exact.
  (2) Seed the off-orbit classes with J-like constraints shifted by Z (each +4 in Z removes one trailing zero), instead of ALL.

## Update 2026-12-05 ~02:35Z: exact range below 24, off-path classes seeded EMPTY (job ...-t24-sweep-gfp, gfpc24.py, gfprun24.py, realcheck24.py)
- Off-path classes start EMPTY instead of from a Z-shifted J. The real run only ever has Z = 1 mod 4, and K = 1,2 mod 4 from sweep 2 of a phase on, so EMPTY is the strongest seed that still holds it.
  This leaves 359 tags in the closure and 89 with nonempty seeds. Any fixed point is sound.
- Rounds 0-12: only 2-8 classes changed per round, automata stayed at most 84 states, and the real run stayed fully inside.
- From round 15 on, changes rose (26 -> 69 classes per round) and automata grew to 624 states by round 29.
- Round 17: the run cut real configurations in phase 8. By round 24 the cut had spread back to the end of phase 7. Phases 9-13 were still inside.
- Root cut: phase 8, K = 25 -> 22, the new edge of the exact range. The word is 1^2 0^2 1^2 0^10 1^4 0^6 1^22 0^2 1^2 0^2.
  The rejecting successor is the big-K class (B6,B1,2), the same mechanism as K = 17 -> 14 with the exact range below 16.
- Diagnosis: near the end of a phase the counter word carries a run of ones whose length tracks K (1^22 at K = 25, 1^20 one sweep later).
  The class "K big, K = r mod 8" lumps K = T+1 together with every larger K. For this word those really do behave differently, so the fixed point has to drop it.
  Widening T only moves the cut to the new boundary.
- Conclusion: a regular language per (K mod 8, Z mod 8) class cannot work here. An invariant needs a relation between K and the length of that run of ones (or the word length), e.g. a counter automaton or an affine constraint, not just residues.

## Update 2026-12-05 ~09:30Z: why the mod-based fixed points fail (posts.py)
CORRECTION to the 02:35Z note: the long run of ones does NOT track K.
- In phase 8 it stays at about 20-22 and in phase 10 at about 28-30, for the whole phase. The word length is also nearly constant within a phase.
- The left part of the word changes slowly, like a counter.

Tests:
- I took the real phase-8 word at K = 25 and set K = 25+8m for m up to 1000, with Z anywhere from 29 to 6669. Every case reached a clean phase change.
- posts.py extracts the concrete abstract successors that gfpc24.pre allows.
  A shortest failing abstract path from that config is 18 steps. It goes K = 25 -> one more cycle as "big K" -> exact countdown -> phase change, and ends out of step at sweep 2 of the next phase.
  This is the same as running the real word with K = 33. The concrete run with K = 33 really does end the phase with a different word (...1^22 0^2 1^2 0^3 instead of ...1^21 0^3 1^2 0^3).
- Shifted-K runs (210 real end-of-phase configs x K+8m, m < 24) found no halts.
  Most return to J within 1-5 sweeps of the next phase. But 60 of them leave the regime for good: a large part of the counter word is absorbed into the block, the word drops to about 15 cells, K changes residue (K = 0,3 mod 4 instead of 1,2), and the countdown pattern changes.

Diagnosis: the word is a counter running in lockstep with K. Which word ends a phase depends on K modulo the counter's period, and that period grows without bound.
No abstraction that keeps only K mod 8 (or any fixed modulus) can separate the real run from the shifted-K configurations that leave the regime.

Phase-level data (phasemap.phases):
- K_next = 2K + c, with c = 2 almost always and c = 10, 18, 22 occasionally (phases 3-6 and 11). Every c seen is 2 mod 4, so K is 2 mod 4 at every phase start, and the countdown 2,1,...,6,5,2 ends at K = 2.
- From phase 15 to 24, the phase-start word ends in 1^r 0^3 with r = 78, 77, ..., 69, dropping by 1 per phase. So there is a slower counter one level up.

Next direction: a phase-level (accelerated) argument instead of a sweep-level fixed point.
1. Describe how one phase transforms the phase-start word (a finite rule set on run lengths), with c read off the word.
2. Prove c = 2 mod 4 always, and that no absorption with a count != 0 mod 4 happens within a phase.

## Update 2026-12-07 ~03:30Z: phase-level structure (tails.py, fullw.py; data in /tmp only, regenerable in ~1.5 min to phase 300)
- Phase-start words are mostly runs of ones separated by 0^3.
  The rightmost run loses one 1 per phase. That covers 285 of 378 phase steps after phase 30, judged by the last runs.
- When the rightmost run reaches 1^2, a borrow episode follows: ...1^b 0^3 1^2 0^3 -> ...1^b 0^7 -> ...1^(b-1) 0^3 1^2 0^2 -> c = 10 with ...1^(b-2) 0^3.
  Episodes occurred at phases 8, 91, 119 and 215, and every c = 10 phase (11, 94, 122, 218) ends one.
- Elsewhere in the word, 0^2 / 0^4 / 0^7 gaps act as signals that move about one run left per phase and merge runs (1^17 0^2 1^75 -> 1^93).
  The left end has its own counter with gaps 0^6, 0^10, 0^14, 0^18.
- Diffing consecutive full words (phases 40-300) gives 3 to 19 separate change regions per phase.
  Abstracting ones longer than 4 to "1^x" gives about 1,090 distinct change types: 2,115 in the middle, 261 at the right end, 116 at the left end.
  The catalogue is therefore large under this abstraction. A usable one needs a better normal form: signals as moving objects with a small set of interaction rules.

## Update 2026-12-07 ~03:50Z: three zones in the phase-start word (phases 40-300)
- RIGHT END: the last run 1^r 0^3 drops by 1 each phase. A borrow episode at r = 2 consumes the next run (c = 10).
- FROZEN MIDDLE: a long stretch of runs that is identical from phase to phase until the right end eats into it.
  It has 25-73 runs in sample phases out of 40-282. Its gaps are 0^3, 0^7 or 0^11 (5,077 / 56 / 42 occurrences), all 3 mod 4, and every run of ones is at least 2.
- LEFT ZONE: about 15-25 runs at the left end that change every phase and look irregular, with gaps 2, 4, 6, 10, 14, ... This is where the word grows, and it deposits runs into the frozen middle.
- Since the frozen middle is the same after a whole phase of K/2 sweeps, the sweeps' carries must pass through it and restore it. Each frozen run acts like a counter digit that completes whole cycles in a phase. This is the lockstep with K.

Proof plan:
(A) Right-end lemma. For a frozen region (runs >= 2, gaps 3 mod 4) followed by 1^r 0^3, prove the decrement and borrow rules with c in {2, 10}, for symbolic run lengths and each gap type (3, 7, 11, ...). Also prove that no sweep in that stretch halts.
(B) Frozen-region lemma. A full phase leaves the frozen region unchanged: each digit's cycle length divides the phase's sweep count.
(C) Left-zone lemma. The left zone only ever deposits runs >= 2 with gaps 3 mod 4, and never halts. This is the hardest part: the zone looks irregular.
- Caveat on (A): within a phase the right end also cycles. Its suffix pattern repeats as 1^x 0^8 / 0^7 / 0^3 1^2 0^3 / 0^3 1^2 0^2, while x goes 20 -> 21 -> 22 -> 20 (phase 8).
  So the state of the right end at K = 2 depends on K0 modulo that cycle length, and the lemma is not purely local in time.
  (A) has to be stated together with the lockstep fact: the phase length K0/2 is a multiple of each digit's cycle.
  Tool for the symbolic parts: tools/py/bbtools/symtm.py (`prove`), as in py/passes.py.

## Update 2026-12-07 ~09:20Z: the word holds binary counters (sweep-level carry depths, phase 13)
- Phase 13: 53,790 sweeps. The word is 114 cells at the start and grows on the right to about 146 by the end.
  Note: aligning from the right is misleading, because the trailing zeros alternate by 1 every sweep. Align from the left.
- For each sweep I recorded the leftmost changed cell, counted from the left end.
  - Right cluster, positions 110-146: the counts double every 4 cells toward the right (... 512, 1024, 2048, 4096, 8192, 10284 at 146).
    This is a binary counter with its low bit at the right end next to the block, one bit about every 4 cells, carries moving left. It is incremented about once per sweep.
  - Middle cluster, positions 28-64: also doubling per 4 cells (64: 2,571; 60: 2,048+1,286; 56: 1,024+1,024; ...). This is a second counter fed by the first one's overflow.
  - Rare carries reach positions 2-24 near the left end.
- Reading: the word is a numeral in some base-2 encoding with about 4 cells per bit, counting sweeps.
  A phase adds about K/2 sweeps and K doubles each phase, so each phase adds roughly one higher power of 2. The "frozen" stretch is bits that are not touched in a phase.
- Next: decode the encoding exactly, i.e. a map from word to integer that increases by 1 per sweep (or per 2 sweeps).
  Then the phase map becomes arithmetic (K' = 2K + c and v' = v + f(K)), and the halting condition (the countdown hitting K = 0, 1 or 3, or B reading 0 1^m 00 with m odd) can be restated as a property of v and K.

## Update 2026-12-08 ~05:50Z: counter digits seen directly (phase 13, every 8 sweeps)
(_ = one 0 cell; numbers are runs of ones; the trailing 0^3/0^4 and the block are omitted)
- The low end cycles with period 32 sweeps: `12 ____ 79`, `13 ___ 79`, `13 ____ 79`, `14 ___ 79` (one step per 8 sweeps). Then it carries left.
- The next digit up toggles between a plain gap `_______` and a gap holding a 2-run `___ 2 ___`, once per 32 sweeps, so its period is 64.
- When it carries, the run to its left absorbs a cell and that gap shrinks by one. For example `8 ________ 12` -> `8 ___ 2 ___ 12` -> `9 _______ 12` -> `9 __ 2 ___ 12` -> `9 ________ 12`(?) -> ... -> `10 _______ 12`.
  The run of ones to the left grows in the process: 8 at sweep 456, 9 from 520, 10 from 648.
- At the start of the phase the right end consolidates: 20 __ 24 __ 31 -> 20 __ 57 -> 79, merging runs into the big 1^79 within 16 sweeps. After that, 1^79 stays put next to the block for the rest of the phase. The counting happens just left of it.
- So the counter's digits are gaps with or without an inserted 1^2, and carries are absorbed into growing runs of ones. This explains the gaps of 0^3 / 0^7 / 0^11 (digit cells) and the steadily growing runs in the frozen middle.
- Next: write the digit rules (gap states, toggle, carry/absorb) as symbolic sweep rules with tools/py/bbtools/symtm.py, and derive the value map. Phases 13-15 are small enough to cross-check the rules exactly.

## Update 2026-12-08 ~10:15Z: the counter ticks once per 16 sweeps (phases 12-15)
- I counted the ones in the word every 8 sweeps. Over phase 15 (215,167 sweeps) the change per 8 sweeps was:
  +1: 13,447; 0: 6,725; -1: 3,361; -2: 2,522; and the more negative values roughly halve each time.
  Phases 12, 13 and 14 show the same shape at half or double the scale.
- 13,447 ≈ 215,167 / 16. So each 16 sweeps the counter takes one increment, which adds a 1. A carry of depth d removes about d ones.
  This is the trailing-ones statistic of a binary counter.
- Over one phase the counter gains K0/32 increments. K0 doubles each phase, so the number of increments doubles too: a fresh binary digit is used up every phase.
- Proof route:
  (1) An encoding E from words to integers, with E(next word after 16 sweeps) = E(word) + 1, proved with symbolic sweep rules (symtm.prove) for each carry depth.
  (2) The phase start then fixes E(w) in terms of K. Show that the K = 2 countdown end and the phase change produce a word whose E fits the next phase, with c = 2 or 10.

## Update 2026-12-09 ~01:40Z: the counter encoding, decoded (bindec.py)
Binary numeral encoding, read left to right:
- a 1-bit is a run 1^2;
- z zero bits between two 1-bits are a gap of 0^(4z+2);
- the numeral ends with a gap 0^(4t+3), which stands for t trailing zero bits.
Examples: n=5 (101) = `1^2 0^6 1^2 0^3`; n=12 (1100) = `1^2 0^2 1^2 0^11`; n=9 (1001) = `1^2 0^10 1^2 0^3`.
- Phase 13: the numeral at the left end of the word goes 1, 2, ..., 208 with every step +1 (207 of 207), sampled once per 256 sweeps.
  To its right a low cycle of period 256 sweeps uses runs 8/9/10 and the 13/14 block. Next to the block sits the static 1^79.
- Phase 12 behaves the same (50 of 50 steps +1).
- Phases 14-15: the word holds several numerals one after another, separated at the 0^(4t+3) terminators. The rightmost numeral counts, and the ones to its left are higher-order and change on overflow.
  Runs such as 1^3, 1^8-1^10 and 1^13-1^14 also appear; they look like the low cycles of other levels.
  bindec.decode only reads the first numeral, so it misses these phases.
- Next: a parser for the whole word as a sequence of [numeral, low-cycle block] levels, and a check that the combined value goes up by 1 per 256 sweeps through phases 12-20.
  Then: the arithmetic of the phase change.

## Update 2026-12-09 ~21:50Z: one numeral with a cursor (wordval.py)
- The "several numerals" in phase 14 are one numeral. A gap of 0^(4t+3) is t zero bits plus a cursor mark, not a terminator.
  Example (phase 14, every 256 sweeps), concatenating the pieces:
  11010010, 11010100, 11010110, 11011000, 11011010, i.e. +2 each step.
- A run 1^3 reads as bits "11" (generally 1^m -> m-1 one-bits?).
  Example: `3 0^19` -> 110000, `3 0^10 2 0^7` -> 110010, `3 0^6 2 0^11` -> 110100, again +2.
- Still open:
  (a) Where the numeral ends and the low block (runs such as 10/12/13/14 next to 1^77-1^79) begins. My cut at the first run > 2 is wrong once 1^3 and 1^10 appear in the numeral (phase 15).
  (b) Gaps 0^1 and 0^5 (1 mod 4) appear in phase 15, apparently a carry or cursor moving mid-step.
  With the naive cut the value steps +1 (phase 13: 207 of 208) or +2 (phase 14, where the low bit sits in the low block).
- Next: define the low block explicitly, read gaps 1 mod 4 as a cursor in transit, and re-test phases 12-20.

## Update 2026-12-10 ~22:00Z: phase 15 adds a third kind of digit; parked here
Phase 15, every 256 sweeps:
- Lowest digit: `2 0^7` vs `0^11` before 12 . 14 . 77, a single bit as before.
- Next digit: a run that trades cells with its gap, `4 0^12` -> `5 0^11` -> `5 0^11` -> `6 0^11`... (m + g = 16 or 17). It cycles over 4 steps of 256 sweeps.
  Gaps of 0 mod 4 (0^12, 0^4) and 1 mod 4 (0^1, 0^5) occur here, so this digit type is not covered by the 1^2 / 0^(4z+2) / 0^(4t+3) code.
- Higher digits: the 0^3 / 0^2 / 0^7 / 0^6 gaps next to `2 __ 10`/`11` toggle as in phases 13-14. The run 10 -> 11 also absorbs carries.
So each phase so far has shown a new digit type: plain binary gaps (phase 13), the cursor gap (phase 14), run/gap cell trading (phase 15).
A proof needs one rule that covers all of them, presumably a single local rewriting of (run m, gap g) pairs that produces every type.
Finding it is open-ended research. The concrete next lead: tabulate, over phases 13-20, every (m, g) -> (m', g') change between samples 256 sweeps apart and look for one small rule set.
- Tabulation done for phases 13-17: 9,322 local changes between samples 256 sweeps apart.
  With ones longer than 3 written as x, there are 214 distinct rewrite rules. The top 25 cover 7,530 of the 9,322 (81%), and their counts roughly halve level by level (840, 420, 210, 105, ...), as in a counter.
  The most common are cursor moves: `1^x 0^4 1^3 0^3 -> 1^x 0^3 1^x 0^3`, `1^2 0^3 1^2 0^3 -> 1^2 0^2 1^3 0^3`, `1^x 0^12 1^x -> 1^x 0^3 1^2 0^7 1^x`.
  Lead for whoever resumes: refine the abstraction (track m mod 4 instead of x) to see whether the 214 collapse to a small closed set.
  A closed set of local rewrites would be the phase-level invariant.
