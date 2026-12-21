# Item 16 of brainstorm-50-dec14: the G06 E0 trio (14 December 2026)

Machines `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---`, `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---`,
`1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---`. Results are in the README section "One table, three right ends" of the
first machine (merge-train patch `g06-trio-right-ends`). This folder keeps the exploratory tools, all of which failed.

- `tokcps.cpp`: n-gram closed position set over run-length tokens (words 0, 1, 10, 01, 1101010, 0011001, counts capped
  at T, single cells capped at 6), K tokens per side, window WMIN..WMAX cells. `REALN=<steps>` marks derivation
  configurations as real/unreal against the run. `tokcps M K T WMIN WMAX [MAXCFG] [v]`. K <= 3 finds a halt
  (the abstraction glues the left end onto a short early tape), K = 4 passes 5e6 configurations. Soundness argument
  not written down or reviewed; do not use it to claim a decision.
- `build.py`, `build2.py`, `cegar3.py`, `dfa_ctl_multi.cpp`: side automata for `tools/c/dfa_ctl.cpp`, learned from
  sampled tapes (`dump.c`): tapes tokenised with fewest stray cells, k-grams of collapsed tokens, times n-grams of cells,
  then refined on dfa_ctl's violations (a representative string of the violating side state plus the pushed cell). With
  k = 4, n = 12, K = 6: 560 rounds, then a halting abstract path at the left end (`0001111...` there, not real). The
  refinement adds spurious strings, so it over-generalises.
- `stray-cells.txt`: the 41 kinds of stray cells (`0`/`1` not part of c, 0011001, 10, 01) in 6,000 sampled tapes of
  the three runs (cut 8 cells from the head), with the collapsed tokens around each.
- `actx2.c`: contexts of a given (state, symbol) read, with counts.

Also run and failed: `tools/c/ngramcps.c` at (NL, NR) up to (24, 24), `-U` up to 8, `-H` up to 3; `tools/c/repwl.cpp`
LEN 2/4/7/14, T 2/3.
