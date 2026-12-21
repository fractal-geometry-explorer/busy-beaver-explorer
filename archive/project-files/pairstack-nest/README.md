# Nested run-length simulator for the 66 pair-stack machines (thread "Simulate holdouts via stack reductions")

Finding (4 Dec 2026): DeepMind's 66 "interleaved pair-stack" HasStackReduction files (cryptids pr/58) contain no
transition rule. Each encodes the tape as digit runs (length stride*a+1) separated by separator runs of length
1..maxSep and proves closure only, i.e. a forbidden-factor invariant (no 1111, no 000, ...). Only the stride-3 pair
(1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA, 1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA) carries a residue
(0-runs of length 1 mod 3). Halting is compatible with every invariant they prove.

Tools here:
- nest.py: tape = stacks of items (word, count); a word is a cell or a tuple of items (runs of runs, folded
  automatically when the top items repeat). Crossing a compound word is simulated once and memoized; crossing
  (X)^n in a fixed state is one chain step.
- nestrule.py: adds one-level cycle rules (counts shift by constants), proved by symbolic replay on the same tape.
- vnest2.py MACHINE MAXSTEPS N: compares tape, head and state with a direct C run (at.c) at N checkpoints.
- runn.py MACHINE SECONDS: depth run.

Validation: logs/v_*.log (to 1e9) and logs/w_*.log (to 1e8): no mismatch at any checkpoint on any of the 66
(49 machines fully checked; on the slowest ones only the early checkpoints were reached within the time limit).
Depth (depth90s.tsv, 90 s each, Python): 10^7 to 10^11 steps on most, 10^19.3 on
1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA. No halt. This is about what direct C simulation reaches, so generic
run-length acceleration does not crack these machines; their long phases need machine-level rules.
branch claude/project-thread-eyyeb9 in ~/bbe, commit ready; bundle pr.bundle (main..HEAD) for restart
