# Long accelerated runs, 16 November 2026 (all trusted, bounded; no halt found)

- 1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---: py/cycle.py (symbolic front, skips K rounds). Counter model reaches round
  561,525,639 with no halt (was 33,199,619). One charged pair, residue 1, 208th from the right end. The decisive event
  (about 2.7e12 rounds out) is beyond memory; it needs a closed form for the front.
  Files: *_cycle.py, *_state_round561525639.pkl (pickle (n0, G, R)).
- 1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---: py/accel.py with c/oracle.c reaches 3.74e216 steps. See its NOTES.md.
- 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA: py/macro4.py (hierarchical symbolic macros on digits.py) reaches
  3.553e38 steps, from 8.6e15 (digit model) and 4.48e19 (msim). Files: *_macro4.py, *_state_3.55e38.pkl.
- 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---: the same macro4.py with the `twin` argument reaches 2.88e90 steps.
  New parse-only wall names were needed: U=11000 (4.07e20) and V=1110 (4.09e20).
  Files: *_state_2.88e90.pkl (pickle (st, T, done)).
- Not accelerated: 1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE and its twin. They have a non-generic left-end event at
  every visit, so a counter phase plus right-end phase model is needed first. Also not accelerated (no time):
  1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD and 1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD.
