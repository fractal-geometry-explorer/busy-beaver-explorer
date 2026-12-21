# Closed-list check at the turn points: 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA (4 December 2026)

Follow-up to `../NOTES.md`. The question: is the set of tape shapes the sweeps meet closed, so that a proof could
enumerate them? **Result: the question reduces cleanly to one countdown, but no closed set was found yet.** The
first three results below are computer checks in Python, not Lean.

## Method

A sweep (from C at the right end, back to C at the new right end) is a rational relation on the counter word w.
The block `1^K 0^Z` is simulated concretely: K and Z are exact below 12 and taken mod 4 above that.
`redcheck.py` and `redcheck2.py` check that this reduction is uniform: 16,000 random words and lengths, with K and
Z shifted by 4, 8 and 16, give the same result, and so does the phase change. The word itself is handled by
crossing sequences at cell boundaries, with the head's return state guessed and then matched at the next boundary.
`rel.py` and `fix.py` do this with at most 12 crossings per boundary; a word that would need more is rejected,
which keeps the check on the safe side. `val.py` compares the relation with `phasemap.full_sweep` on 300 random
words: same output word and the same K and Z mod 4 every time.

## Results

1. **No single sweep can halt while the block has at least 1 one** (K ≥ 1, Z odd), whatever the counter word is
   (`pc.py`: the language of safe words is all words for K = 1 to 39, and the reduction covers larger K). Only
   K = 0 has unsafe words. The 310,100 sweeps of `rtest.py` from random words with a huge block agree: no halt.
2. **Sweeps with K = 2 or K ≥ 4 leave Z odd for every word** (`zpar.py`). Only K = 1 (most words) and K = 3
   (words ending in 000) can make Z even, and with Z even the next sweep halts at the right end.
3. **So the machine halts only if the countdown of the block at the end of some phase lands on K = 0, 1 or 3
   instead of 2.** In the real run K steps down by 1 from K ≡ 2 (mod 4) and by 3 from K ≡ 1. Every phase from 1 to
   300 ends 10, 9, 6, 5, 2 and changes phase at K = 2 (`pcK.py`), and all 53,761 sweeps with K ≥ 16 in
   phases 1 to 14 have K ≡ 1 or 2. Whether a sweep keeps this step depends only on the right end of the word:
   the words that break it are a 20-state automaton (`drop.py`), for example `10` or `11` at the right end.
   Real words never break it.

This replaces the condition in `../NOTES.md` (runs that C erases stay 0 or 1 mod 4) with a simpler, equivalent
target: **the block length stays in step mod 4 with the counter's right end**.

## Closed sets tried (none closed yet)

- **Largest closed set of (K, Z, word) with no halt** (`gfp.py`, `gfprun.py`; long-run job
  `...-closed-sweep-gfp`, now stopped). Over 202 (K, Z) classes the automata grew about 1.35 times per round
  (154 states, then 247, ... 3,811 at round 8). The growth sits in the phase-change classes, whose safety depends
  on the whole next phase. The real phase starts (1 to 120, 376, 800) stayed inside at every round.
- **Largest set that stays in step within a phase**, with the block treated as unbounded (`within.py`). It grows
  linearly, about 20 states a round (20, 29, 40, 51, 66, ... 251 at round 14). Each round excludes a longer member
  of a family of right ends: `1000`, `11010`, `11100`, then `100010`, `1101010`, then `10000000`, `110101010`,
  then `1000000010`, ... These are words that fall out of step only after about n sweeps. A widening that names
  this family (and checks that real words avoid it) is the most promising next step.
- **n-gram languages of the real words** (n = 8, 11, 14, with markers for the left end and the block;
  `ngram2.py`, `ng2.py`, `ngcheck2.py`). They accept every sampled real word (`sanity3.py`) but are not closed.
  The counterexamples (`1^2 0^7`, `1^2 0^12`, `1111000110`) all stay in step when run (checked directly). Their
  successors just contain factors the sample never showed. So this says the n-gram languages are too narrow, not
  that something is dangerous.

## What would finish it

Find a regular language J of counter words, tagged with K mod 4 ∈ {1, 2}, such that (a) every sweep maps J into J
and keeps the step (one run of `ng2.pre3` with J as the target), (b) the phase-change sweeps (K = 13 down to 2, run
exactly) map J into J with the new K ≡ 2, and (c) the phase-1 word is in J. Ways to get J: widen the linear
sequence from `within.py`, or learn J from the real words with a more structural automaton (L* style, using
the relation as the equivalence oracle). With J in hand, the remaining trust is in the reduction lemma (K and Z
mod 4 above 12) and the crossing-sequence code. Both are small enough to port to Lean.
