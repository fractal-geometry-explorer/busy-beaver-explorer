## Halting odds of the halts-iff machines

63 undecided machines whose halting Lean reduces to an explicit map carry a `halting_odds` field in `status.json`: the chance that the run ever halts if the map's residues behave like random numbers, counted from the deepest point checked, and the chance of a halt within about 100 times the compute already spent. Heuristics, not results. Machines with odds near 1 are where a halt hunt pays, if the halt is in reach; machines with negligible odds can only be settled by a proof, which is most plausible where the halting set is a residue condition (target `power`).

| route | machine | P(ever halts) | next 100x compute | halting target | rank |
|---|---|---|---|---|---:|
| certify the halt found | `1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC` | 1: the halt was found (about 3.47*10^41 steps) | done | exact | 1 |
| a halt hunt pays | `1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---` | about 1 (about 0.27 hits per decade of size) | about 0.2 for 100 times the compute spent (one more decade of size) | exact | 488 |
| a halt hunt pays | `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD` | about 1 (0.24 expected hits per tenfold of passes) | about 0.4 for 100 times the 10^11 passes run; median halt near 10^14 passes | exact | 41 |
| a halt hunt pays | `1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE` | about 1 (0.26 expected hits per tenfold growth of x) | about 0.15 for 100 times the 10^11 rounds run | exact | 54 |
| a halt hunt pays | `1RB---_0RC0RB_1LD1LE_1LC1RF_1RB0LE_1RA0RD` | about 1 (halts with probability 1) | high: an outside repository reports the halt near 1.9e12 passes | word | 2 |
| a halt hunt pays | `1RB---_1LC0RB_0LD0LC_1RE1RB_1RD1LF_1LA0LE` | about 1 (halts with probability 1) | high: an outside repository reports the halt near 7.5e11 passes | word | 4 |
| a halt hunt pays | `1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LA---` | about 1 (halts with probability 1) | high: an outside repository reports the halt near 2.0e12 passes | word | 5 |
| a halt hunt pays | `1RB0RF_1LC---_1LF1LD_1RE0LD_0RC0RE_1LC1RA` | about 1 (halts with probability 1) | high: the vampire Markov model expects the halt near 10^12 half-phases | word | 3 |
| probably halts, out of reach | `1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA` | about 1 (0.02 to 0.03 per doubling of the tape) | a few percent for 100 times the compute spent | power | 114 |
| probably halts, out of reach | `1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB` | about 1 (about 0.01 per doubling of the tape) | a few percent for 100 times the compute spent | exact | 100 |
| probably halts, out of reach | `1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB` | about 1 (about 0.01 per doubling of the tape) | a few percent for 100 times the compute spent | exact | 101 |
| probably halts, out of reach | `1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA` | about 1 (1/2 per budget) | none: the next decision is about 2^1478 rounds away | coin | 375 |
| probably halts, out of reach | `1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE` | about 1 (1/4 per budget end) | none: the next budget end is about 2^399,946 phases away | coin | 305 |
| probably halts, out of reach | `1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE` | about 1 (1/2 per epoch) | none: epoch 4 ends after more than 10^(10^39,989) steps | coin | 307 |
| probably halts, out of reach | `1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA` | about 1 (1/5 per cycle) | none: the third cycle needs about 5*10^2901 phases | coin | 308 |
| probably halts, out of reach | `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB` | about 1 (1/3 per round) | none: round 4 needs the parity of a 3/2 map iterated about 10^22 times | coin | 376 |
| probably halts, out of reach | `1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA` | about 1 (1/4 per phase) | none: phase 3 needs a residue of a number with 10^101 digits | coin | 236 |
| probably halts, out of reach | `1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD` | about 1 (about 10^-15 per round) | about 4*10^-4 for 100 times the 4.3*10^9 rounds run | word | 168 |
| probably halts, out of reach | `1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC` | about 1 (1/3 per epoch) | none: the fourth epoch lasts about 10^24,684,623 macro steps | coin | 492 |
| probably halts, out of reach | `1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE` | about 0.4 (else a translated cycler, 0.6) | none: the fourth epoch takes about 10^1138 macro steps | coin | 491 |
| probably halts, out of reach | `1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA` | about 0.06 | none: level 2 ends after about 10^770 phases | coin | 239 |
| a proof is the only route | `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD` | about 10^-5 | about 10^-5 for 100 times the compute spent | exact | 489 |
| a proof is the only route | `1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_---0RB` | about 10^-10 | negligible | power | 105 |
| a proof is the only route | `1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE` | below 10^-10 | below 10^-10 | exact | 226 |
| a proof is the only route | `1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC` | about 10^-10 | below 10^-10 | exact | 374 |
| a proof is the only route | `1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE` | below 10^-10 | below 10^-10 | exact | 227 |
| a proof is the only route | `1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE` | below 10^-10 | below 10^-10 | exact | 228 |
| a proof is the only route | `1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE` | below 10^-10 | below 10^-10 | exact | 237 |
| a proof is the only route | `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE` | about 10^-11 | below 10^-11 | exact | 235 |
| a proof is the only route | `1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF` | below 2^-80 | negligible | power | 452 |
| a proof is the only route | `1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF` | below 2^-80 | negligible | power | 454 |
| a proof is the only route | `1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB` | about 5*10^-25 | negligible | power | 89 |
| a proof is the only route | `1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC` | about 10^-300 (on the fitted map) | negligible | exact | 487 |
| a proof is the only route | `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD` | below 10^-1000 | negligible | walk | 198 |
| a proof is the only route | `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA` | about 10^-1,170 | negligible | exact | 238 |
| a proof is the only route | `1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD` | below 10^-1700 | negligible | exact | 213 |
| a proof is the only route | `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD` | about 10^-7,000 | negligible | exact | 309 |
| a proof is the only route | `1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA` | about 10^-10,400 | negligible | walk | 312 |
| a proof is the only route | `1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB` | about 10^-14,000 | negligible | exact | 303 |
| a proof is the only route | `1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE` | about 10^-20,000 | negligible | exact | 217 |
| a proof is the only route | `1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB` | about 2^-80,000 | negligible | power | 219 |
| a proof is the only route | `1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB` | about 10^-28,700 | negligible | walk | 372 |
| a proof is the only route | `1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA` | about 10^-96,600 | negligible | exact | 321 |
| a proof is the only route | `1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC` | about 10^-99,900 | negligible | walk | 310 |
| a proof is the only route | `1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA` | about 10^-104,000 | negligible | walk | 377 |
| a proof is the only route | `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE` | below 10^-200,000 | negligible | exact | 221 |
| a proof is the only route | `1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC` | about 10^-205,000 | negligible | power | 255 |
| a proof is the only route | `1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---` | about 10^-1,420,000 | negligible | walk | 373 |
| a proof is the only route | `1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE` | about 10^-1,600,000 | negligible | exact | 229 |
| a proof is the only route | `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA` | about 10^-1,800,000 | negligible | exact | 311 |
| a proof is the only route | `1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE` | about 10^-1,800,000 | negligible | exact | 306 |
| a proof is the only route | `1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD` | about 10^-1,800,000 | negligible | exact | 214 |
| a proof is the only route | `1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA` | about 10^-1,906,000 | negligible | walk | 186 |
| a proof is the only route | `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` | about 10^-1,960,000 | negligible | exact | 313 |
| a proof is the only route | `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` | about 10^-94,000,000 | negligible | power | 230 |
| a proof is the only route | `1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC` | about 10^-120,000,000 | negligible | power | 218 |
| a proof is the only route | `1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE` | about 10^-120,000,000 | negligible | power | 220 |
| a proof is the only route | `1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD` | about 10^-2,800,000,000 | negligible | power | 254 |
| work out the model | `1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD` | not computed (likely negligible, as its mirror) | unknown | power | 435 |
| work out the model | `1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD` | not quantified (small) | small: closest c = 2 in 2*10^10 pass starts | exact | 367 |
| decode first | `1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA` | no model yet | unknown | unknown | 496 |
| decode first | `1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA` | no model yet | unknown | unknown | 490 |
| decode first | `1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC` | no model yet | unknown | unknown | 155 |
