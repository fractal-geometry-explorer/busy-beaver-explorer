# Same-table transfer (18 Dec 2026, thread "Reuse proofs across same-table machines")

Source: holdouts/related.json (130 same-table groups), standings from build_pages.index_rows.

## Mixed decided/open groups
Only 3 now (not 5), and all are the vampire family (parked since 5 Dec, holdouts/parked.json):
open O1/O3/O4 members share tables with the computed O2 halters, but sit on different orbits of the same
(context, n) map. The O2 halt does not transfer; each orbit needs its own vstream run (35-90 GB state).

## Done (PR on busy-beaver-explorer)
- 1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC -> siblings 22465, 126070: step map + integer model carry over
  (lean/Siblings.lean); model hypothesis holds 3e6 steps from both seeds.
- 1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF token map -> 108051 (1RB0LF_1RC0LB top folder): unconditional halts_iff
  (lean/Sibling.lean).

## Candidates not yet checked (one member has a reduction, sibling(s) do not)
- 1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA (XOR sweep, halts_iff_zone) -> 1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB
- 1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA (stack model, halts_iff_model) -> 1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC
- 1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB (hybrid map) -> 1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD, 1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE
- 1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD (gap counter, halts_iff_hybrid) -> 1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---
- 1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA--- (halts_iff_collision, table-level) -> 1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF
- 1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA (steady regime) -> 1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB
Recipe: rename the sibling onto the reduced table (scratch tm.py match), run it from the image of A, look for the
reduced machine's macro configuration; if found, generalise the reduction's seed (orbitFrom pattern) and add the
bridge with TM.halts_of_map + renameCfg/mirrorCfg.
