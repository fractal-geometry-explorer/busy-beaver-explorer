# Closed tape language attempts for U = 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF (20 Nov 2026)

Goal: a regular invariant (TM.CTL.not_halts in tools/lean/TM/CTL.lean) excluding the halt.

Tape shapes (direct simulation, 3e8 steps): left side (tape order) is a string over {1, 01} (no 00) except a marker
word 1101100 present about a quarter of the time; right side is a list of 1^j 00 and 10 tokens. A halt needs B
reading 0 just right of a 100, i.e. immediately right of the marker with the following cell 0.

Tried (wctl2.py: exact k-cell windows each side, beyond them an inward DFA):
- DFA = local language of length-F factors seen in the run (dense first 3e6 steps, sparse to 1e9), F = 8..20,
  windows k = 4..22: never closed. Failures are real windows with spurious tails: the local language admits tails
  the run never makes, and the machine then writes factors never seen (dbg.py finds the last real config of a path).
- Adding a parity automaton for right tokens 1(11)^n00: wrong, the right side also holds even runs (11)^(n+1)00.
- satctl.json (16 Nov): no DFA pair up to 11 states per side.
Conclusion so far: a tape-level regular invariant, if one exists, needs the counter's structure (which word follows
which, linked counts in PL/DEF words), not a local language.
