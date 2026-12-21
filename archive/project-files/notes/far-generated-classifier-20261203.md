# What busycoq's generated FAR proof of 1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD teaches (3 Dec 2026)

Full write-up: holdouts/1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD/README.md, section "How the upstream proof works".
- busycoq verify/CTL.v module FAR accepts a DFA given as code (dfa_trans with global state), explored lazily. The proof
  file (verify/SpaghettiS16FAR.v, 69c20cb) is a generator: samples round trips on synthetic tapes of a digit grammar,
  labels cuts by (grammar position, crossing history), builds an NFA, determinizes lazily; abstract state space
  (junk, top bits of number) closes at 348 states. Recompiled here in 37 s (Coq 8.20.1 via nix profile, coq_8_20).
- Emergent law (py/div3.py): zone digits (0110=0, 0111=1) as number a with L digits; next right visit b with
  3b = a + m 2^L, m in {2,3,4} unique. 81/81 clean pairs to 8e7 steps.
- Screen tools/c/xseq.c (per-epoch crossing sequences) over all 608: results in notes/xseq-screen-608-20261203.txt.
  262 machines bounded at one end (mostly bouncers). Of 17 Spaghetti machines, only this one; the others have
  3e3..6e5 distinct sequences, still growing. So the generator does not transfer directly to the Spaghetti family.
- 011f8d6 also converted 1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF's recursive proof into a raw FAR certificate
  with a hand-written ~40-class DFA (fails the xseq screen, so FAR-with-code is broader than this generator).
