# 99198 residue contexts (4 December 2026)

Merged as PR 772 (README section "Residue contexts and one-cycle scans").

Follow-up the same day, toward the one-cycle property (every list of blocks 1 mod 3 comes back):
- ctl-modrun/nggrow.py with K = 6, n = 3, nothing forbidden, no config limit: round 11 reaches an abstract
  halt (6.2e6 configs). The growth admits a closed left run of class 8 (2 mod 3) and the halt follows from it
  (grow_k6nf.log). The earlier "no halt in 28 rounds" (K = 6) came from the 4e6 config cap hiding it.
- So run-length classes mod 3 with n-gram context are not enough at K <= 6. Next idea: a token-level abstraction
  (runs of 110 as one token with count class 0/1/2+, digit units as letters), with symbolic rounds as transducers.

## Left-end-visit grammar (4 December, afternoon)

Scripts in lv-grammar/. Tested candidate invariants for the tapes at left-end visits (E on the blank left of the tape):
- Counter form 0((110)*(10|1|101|11))*: random members built with short runs stay in the form (120,000 visits),
  but the form also contains halting tapes such as 0 1^16 0 11 (digits `1` side by side with empty runs).
  Same for "no 00": 30 of 20,000 random no-00 words halt (r00.c), all with a long run of ones.
- Run lengths limited to a set {1..k}: not closed for any k tried (adjacent runs merge into k+1, rruns.c).
- Run-length 3-gram language learned from 900,000 visits (300 lists and the real run, gram.py/iter.py): 98.7% of
  rounds stay inside; growing it by the escapes makes run lengths grow by about 2 per round (max 7 -> 16 in 4 rounds)
  and a halt appears in round 4.
So the safe tapes are not described by local run statistics: runs of ones stay short only because of how the counter
sets them up, which is the numeric relation the README described. A proof needs the counter's own structure
(digits with their phase), not run-length languages.

## Token grammar (digit runs with 110-run counts 0/1/2+), 4 December evening

tok2.py/titer.py. Tokens (k, a): k runs of length 2 (110 units, class 0/1/2+) then a run of ones a != 2.
n-gram languages learned from 1.1e6 real visits (n = 2: 183 grams, n = 3: 960, n = 4: 3,322). Random members:
no halt in 450,000 rounds each, but 0.5-2% of rounds leave the language. Growing by the escapes (n = 2): the
digit runs at the left end grow by about 3 per round (max 6 -> 19 in 4 rounds) and 7 halts appear in round 3.
Same failure as the plain run-length grammar: local context does not keep the runs of ones short.
