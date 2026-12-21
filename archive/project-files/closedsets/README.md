# Closed sets when one stack settles (thread notes, 4 December 2026)

Goal: N2-style proofs for the 66 interleaved pair-stack holdouts: a set of stack values (block lengths mod m) that the
wall cycle maps into itself and that avoids the halt.

## Tools here
- `rwlcps.cpp` (needs `tm.h`): a new generic decider combining RepWL and NGramCPS. Tape = runs of LEN-cell words with
  counts exact below T or ">= T and = r mod M"; a run crossed in one state and direction is crossed in one macro step
  (keeps the residue); only the K nearest runs per side are kept, farther ones rebuilt from recorded K-grams (with an
  END marker). `rwlcps MACHINE LEN T M KL KR [MAXCONF]`; `TRACE=1` prints the abstract path to a halt.
  A first version had a soundness bug (an extended window was merged before extension); it reported NONHALT for all
  66, which is how it was caught. Fixed version: sanity checks pass (BB(2) and BB(5) champions reach halt; simple
  non-halters close). A random-halter soundness test was started but not finished; re-run before trusting any hit.
- `resscan.c`: residues of interior run lengths at new-extreme events (`res66.txt`, 3e8 steps per machine).
- `ext.c`, `around.c`: RLE tape at extreme events / around the head.

## Results
- `sweep66_small.txt`: LEN 1-4, T 2-3, M in {1,2,3,4,6}, K in {2,3,4}: no closed set for any of the 54 machines that
  finished (the rest were cut off). Larger K (to 8) and LEN 2 on `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC` also
  fail: the abstract paths to the halt go through mid-sweep tapes that the windows cannot tell apart from real ones.
- Residue signals in `res66.txt` (interior runs only, bounded run lengths ignored):
  - 1-runs odd (or exactly 2): `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC`, `..._---1RE`, `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD`,
    `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA`.
  - 1-runs = 2 mod 4 (or 1): the E1 cluster `1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---`, `1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---`,
    `1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---`, `1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---`.
  - 1-runs = 1 mod 3 (or 2): `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD`, `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC`.
  - 0-runs odd (1 or 3): `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`, `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC`.
  These are candidate residue shields; the closure step needs the per-visit stack rule.

## Update 4 December, 01:40 UTC
- The sister thread will not derive per-visit rules after all (DeepMind's files only carry forbidden-factor closure).
  Its pointers to existing exact models are in its message; `/mnt/project-files/pairstack-nest/table66.md` lists them.
- Leads checked: `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA` has a proof on its page that no regular invariant works.
  `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD` already has a parity-window closed language that confines halts to the
  far end; what is left is a chaotic junk region, not a residue question.
- `rwlcps` now takes `OFF=1` (start inside a block, for the other pair alignment). On the defect-sea pair
  `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` / `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC`, LEN 2 and 6, both
  alignments, K 3-6, T 2-3, M 1-3: every run reaches a halt in the abstraction or passes 10^6 configurations.
- Next step if continued: extract the round-trip transducer on defect strings for that pair and search regular
  invariants of the defect CA directly (their README's "For later").
