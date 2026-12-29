# Halting odds of the 374 open machines that had none (8 December 2026)

**Calibration (21 December 2026):** [ODDS_CALIBRATION.md](ODDS_CALIBRATION.md) scores these rows against the 22 decisions made since. No row was contradicted. The target class predicts which machines get decided. The numeric odds have not yet been tested.

Brainstorm item 16 of 8 December. Before this, 108 of the 482 open holdouts had a `halting_odds` field in `status.json`; now all 482 do. Each of the 374 new rows was worked out from the machine's own README, status claims and tools, reusing the lemma-odds classes ([LEMMA_ODDS.md](LEMMA_ODDS.md)), the random-residue models and the near-miss rows of same-table or mirrored relatives, plus short runs of the repo's own simulators where noted in `basis`. They are heuristics, not results, and most are low confidence (215 low, 156 medium, 3 high).

Route `decode` (no random model yet) is the decode queue; target `regular` means the decoded run has no random element and the halting configuration is excluded by its observed shape, so a proof needs that shape as an invariant.

| route | machines |
|---|---:|
| certify the halt found (`verify`) | 1 |
| a halt hunt pays (`hunt`) | 2 |
| probably halts, out of reach (`neither`) | 27 |
| a proof is the only route (`proof`) | 150 |
| work out the model (`model`) | 43 |
| decode first (`decode`) | 151 |

| target | machines |
|---|---:|
| `unknown` | 163 |
| `regular` | 56 |
| `exact` | 34 |
| `word` | 35 |
| `coin` | 22 |
| `power` | 21 |
| `blocked` | 17 |
| `receding` | 20 |
| `walk` | 6 |

## Caveats worth checking first

- The F10 pair `1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA` and `1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA` (settled 9 December): a run of the common list map to 2^34 records (`F10-doubling/cpp/f10hunt.cpp`) shows that the expected power-of-2 hits per doubling fall like 1/n, fitted 1.0/(n + 3) at 2^n records. So the model sum diverges, but only like log log. The partner README's "converges" was wrong, and so was the 8 December runs' "no decay". See the hunt section of `F10-doubling/README.md`.
- The halving cascade `1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---`: the naive power-of-2 model predicts about 10 hits by now and none happened; the carries' odd parts cluster, so the model is wrong and the row is left at `model`.
- The Pascal list machines carry two readings: the perturbed hazard (0.2 to 1% per dangerous crossing) gives odds about 1, but the real orbits have had no dangerous crossing for a long time, so their own hazard is unknown.

## All rows

| route | machine | P(ever halts) | next 100x compute | target | confidence |
|---|---|---|---|---|---|
| decode the fresh deep counter | [`1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---`](1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---/README.md) | unknown (the accelerated run that reached a halt is withdrawn: its stand-in step rests on an assumption the real run breaks at event 62,084) | unknown | exact | low |
| a halt hunt pays | [`1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC`](1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC/README.md) | about 1 if each S event is an independent trial with a fixed chance; that chance is not measured | unknown per event (1 halt in 10 synthetic tests, with an even counter, which the run never has); a halt also needs a run of exactly two 1s, and away from the left end all runs seen are odd | coin | low |
| a halt hunt pays | [`1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE`](1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE/README.md) | 1: an exact run by the phase rule, proved in Lean, halts in the phase after phase 3,249,997 (decided 26 December 2026) | done | word | high |
| probably halts, out of reach | [`1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA`](1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA/README.md) | about 1 in the model, through a sum that diverges like log log (1.0/(n + 3) expected hits per doubling at 2^n records; no stop in 1.5*10^12 records) | about 0.06 for the next 7 times the compute; about 0.023 per further doubling | power | medium |
| probably halts, out of reach | [`1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA`](1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA/README.md) | about 1 in the model, through a sum that diverges like log log (1.0/(n + 3) expected hits per doubling at 2^n records; no stop in 1.5*10^12 records) | about 0.06 for the next 7 times the compute; about 0.023 per further doubling | power | medium |
| probably halts, out of reach | [`1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---`](1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---/README.md) | about 1 if the steered-run hazard (0.3 to 1% per reset) applies to the true orbit | about 10^-2 or less: a few more phases, each at well under 1% | coin | low |
| probably halts, out of reach | [`1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---`](1RB0RA_0RC0LE_0LD1RA_1LB0RF_0LD1LC_1RD---/README.md) | about 1 if the steered-run hazard (0.3 to 1% per reset) applies to the true orbit | about 10^-2 or less: a few more phases, each at well under 1% | coin | low |
| probably halts, out of reach | [`1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC`](1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC/README.md) | about 1 (each epoch-ending end event halts with a chance of roughly 1/4 to 1/2) | none: the next end event is about 2^(2.5*10^9) sweeps away | coin | low |
| probably halts, out of reach | [`1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF`](1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/README.md) | about 1 in the perturbed-hazard model (low confidence) | about 1 to 4% if the perturbed hazard holds (100 times the compute is about 10 times the list steps, about 4 more epochs); likely less, since the real orbit shows no dangerous crossing lately | coin | low |
| probably halts, out of reach | [`1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF`](1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF/README.md) | about 1 in the perturbed-hazard model (low confidence) | about 1 to 4% if the perturbed hazard holds (100 times the compute is about 10 times the list steps, about 4 more epochs); likely less, since the real orbit shows no dangerous crossing lately | coin | low |
| probably halts, out of reach | [`1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB`](1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB/README.md) | about 1 (about 0.47 per era; the present era alone halts with chance about 0.47) | none by simulation: the present era ends near 10^99 steps; its outcome g(512) is a fixed computation of about 10^21 operations | coin | medium |
| probably halts, out of reach | [`1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB`](1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB/README.md) | about 1 in the perturbed-hazard model (low confidence) | about 1 to 4% if the perturbed hazard holds (100 times the compute is about 10 times the list steps, about 4 more epochs); likely less, since the real orbit shows no dangerous crossing lately | coin | low |
| probably halts, out of reach | [`1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC`](1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC/README.md) | about 1 (about 1/4 per far-end contact) | none: the next far-end contact is about 2^19,000 sweeps away | coin | low |
| probably halts, out of reach | [`1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE`](1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE/README.md) | about 1 (about 1/3 per far-end contact) | none: the next far-end contact is about 2^(3*10^8) sweeps away | coin | medium |
| probably halts, out of reach | [`1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD`](1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD/README.md) | about 1 if far-end contacts behave like the small-block model (all 2,000 runs halt within 12 events); the per-contact chance on the true tail is not measured | none: the next far-end contact is more than (4/3)^(4.67*10^35) sweeps away | coin | low |
| probably halts, out of reach | [`1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE`](1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE/README.md) | about 1 in the model (about 0.02 to 0.05 halting restarts expected per tenfold of passes, with no sign of decay) | about 5% for 100 times the 4.29*10^10 passes of c/model.c (two more decades of passes) | coin | low |
| probably halts, out of reach | [`1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC`](1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC/README.md) | about 1 (about 0.12 per overflow) | none: the next overflow is about 2^(1.3*10^5) sweeps away | coin | low |
| probably halts, out of reach | [`1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---`](1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/README.md) | about 1 in a coin model (each A phase makes an unsafe charge with chance about 1/3), but only after astronomically many rounds; both charges made so far are safe | none: the next A phase is in round 1.6*10^16, beyond the exact run (1.94*10^10 rounds) | coin | low |
| probably halts, out of reach | [`1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC`](1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC/README.md) | about 1 (about 1/9 per run-out) | none: the next run-out is about 10^(10^11) steps away | coin | medium |
| probably halts, out of reach | [`1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF`](1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF/README.md) | about 1 (about 0.01 halting lists per doubling of the event count) | about 0.07 for 100 times the 1.1*10^12 events run (6.6 more doublings at about 0.01 each) | exact | low |
| probably halts, out of reach | [`1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC`](1RB1LA_1LC0RA_0LF0LD_1RE1LD_1RE0RB_---0LC/README.md) | about 1 (about 0.02 expected hits per e-fold growth of the tape) | about 0.1 for 100 times the 2*10^8 map steps run, if the tape grows in proportion | power | low |
| probably halts, out of reach | [`1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`](1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA/README.md) | about 1 (about 10^-38 per phase) | about 10^-38 (100 times the compute is about 2.4 more phases) | word | low |
| probably halts, out of reach | [`1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---`](1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---/README.md) | about 1 in the random-residue model (about 10^-38 per phase) | about 10^-38 | word | medium |
| probably halts, out of reach | [`1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD`](1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD/README.md) | about 1 (about 2^-303 per sweep, a halt near 10^200 steps) | about 10^-85 for 100 times the compute spent | word | medium |
| probably halts, out of reach | [`1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---`](1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---/README.md) | about 1 (about 3.7*10^-4 per cycle-level step; a halt after a number of phases with hundreds of digits) | about 10^-9 for 100 times the compute spent | word | medium |
| probably halts, out of reach | [`1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---`](1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/README.md) | about 1 (hazard about 10^-38 per phase) | about 10^-38 | word | medium |
| probably halts, out of reach | [`1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA`](1RB1RA_1LC0LF_1RA1LD_1LB1LE_0LC0RD_---0RA/README.md) | about 1 (about 0.4% per right-end visit) | about 2%: 100 times the compute is about 10 times the visits (cost grows like visits squared), 3.3 doublings, about 5 right-end visits | word | low |
| probably halts, out of reach | [`1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC`](1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC/README.md) | about 1 (about 2^-303 per sweep, a halt near 10^200 steps) | about 10^-85 for 100 times the compute spent | word | medium |
| probably halts, out of reach | [`1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---`](1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---/README.md) | about 1 (hazard about 10^-38 per phase) | about 10^-38 | word | medium |
| probably halts, out of reach | [`1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB`](1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB/README.md) | about 1 in the model (about 1/4 per event) | none: the next event is about 2^2600 sweeps away | coin | low |
| a proof is the only route | [`1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---`](1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---/README.md) | about 10^-6 or less | negligible | exact | medium |
| a proof is the only route | [`1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF`](1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF/README.md) | about 4*10^-9 | about 10^-9: 100 times the 10^11 sweeps adds only a few left-end visits, each with v above 10^10 | power | medium |
| a proof is the only route | [`1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA`](1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA/README.md) | about 10^-15 | negligible | power | low |
| a proof is the only route | [`1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---`](1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---/README.md) | below 10^-15 | negligible | power | low |
| a proof is the only route | [`1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE`](1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE/README.md) | below 10^-18 | negligible | power | low |
| a proof is the only route | [`1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB`](1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB/README.md) | below 10^-20 (rough) | none: no halt in reach | word | low |
| a proof is the only route | [`1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---`](1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---/README.md) | below 10^-20 (rough) | none: no halt in reach | word | low |
| a proof is the only route | [`1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---`](1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---/README.md) | about 10^-37 | negligible | exact | low |
| a proof is the only route | [`1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD`](1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD/README.md) | below about 10^-51 | negligible | word | low |
| a proof is the only route | [`1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE`](1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE/README.md) | below about 10^-51 | negligible | word | low |
| a proof is the only route | [`1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---`](1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---/README.md) | about 10^-56 | negligible | power | medium |
| a proof is the only route | [`1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---`](1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/README.md) | about 10^-95 | negligible | exact | low |
| a proof is the only route | [`1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---`](1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---/README.md) | about 10^-95 | negligible | exact | low |
| a proof is the only route | [`1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD`](1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD/README.md) | about 10^-140 | negligible | exact | low |
| a proof is the only route | [`1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB`](1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB/README.md) | about 10^-240 | negligible | exact | medium |
| a proof is the only route | [`1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA`](1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA/README.md) | about 10^-360 | negligible | exact | medium |
| a proof is the only route | [`1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---`](1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---/README.md) | about 10^-364 | negligible | power | medium |
| a proof is the only route | [`1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---`](1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---/README.md) | about 10^-818 | negligible | power | medium |
| a proof is the only route | [`1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD`](1RB1LB_1LC1LA_1RD0LB_1RA1RE_1RF0RD_---1RD/README.md) | about 10^-840 (rough) | negligible | word | low |
| a proof is the only route | [`1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB`](1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB/README.md) | about 10^-900 (about 10^-2,700 from the 2,999 resets of the heuristic rule) | negligible | exact | medium |
| a proof is the only route | [`1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---`](1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---/README.md) | about 10^-968 | negligible | power | medium |
| a proof is the only route | [`1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---`](1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---/README.md) | about 10^-968 | negligible | power | medium |
| a proof is the only route | [`1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE`](1RB0RB_1LC0LF_1RD0LB_1RE1RC_0RA---_1LA1RE/README.md) | below 10^-1000 (heuristic) | negligible | exact | medium |
| a proof is the only route | [`1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE`](1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE/README.md) | about 10^-1,000 | negligible | exact | medium |
| a proof is the only route | [`1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB`](1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB/README.md) | below 10^-1000 (heuristic) | negligible | exact | medium |
| a proof is the only route | [`1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD`](1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD/README.md) | below 10^-1,000 (heuristic) | none: a halt in reach would need a block of 1s thousands of times longer than any seen | word | low |
| a proof is the only route | [`1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA`](1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA/README.md) | below 10^-1,000 (heuristic) | none: a halt in reach would need a block of 1s thousands of times longer than any seen | word | low |
| a proof is the only route | [`1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---`](1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---/README.md) | below 10^-2,490 | negligible | exact | medium |
| a proof is the only route | [`1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD`](1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD/README.md) | about 10^-2,950 | negligible | exact | medium |
| a proof is the only route | [`1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA`](1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA/README.md) | below 10^-30,000 (and doubly exponentially smaller at the deepest round) | negligible | word | medium |
| a proof is the only route | [`1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---`](1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---/README.md) | below 10^-60,000 (heuristic) | negligible | power | low |
| a proof is the only route | [`1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF`](1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF/README.md) | about 10^-60,000 | negligible | walk | medium |
| a proof is the only route | [`1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`](1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/README.md) | about 10^-281,000 | negligible | power | medium |
| a proof is the only route | [`1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA`](1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/README.md) | about 10^-657,000 | negligible | power | medium |
| a proof is the only route | [`1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC`](1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC/README.md) | 0: never halts, proved in Coq here (28 December 2026) | decided | n/a | high |
| a proof is the only route | [`1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB`](1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/README.md) | about 10^-8,000,000 | negligible | exact | medium |
| a proof is the only route | [`1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD`](1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD/README.md) | 0: never halts, by BGGBacioiuC's Coq proof, compiled here (29 December 2026) | decided | n/a | high |
| a proof is the only route | [`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---`](1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---/README.md) | about 10^-110,000,000 | negligible | power | medium |
| a proof is the only route | [`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---`](1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF1RC_1RA---/README.md) | about 10^-110,000,000 | negligible | power | medium |
| a proof is the only route | [`1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB`](1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB/README.md) | 0: never halts, by BGGBacioiuC's Coq proof, compiled here (29 December 2026) | decided | n/a | high |
| a proof is the only route | [`1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD`](1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD/README.md) | about 10^-(7.7*10^9) | negligible | power | medium |
| a proof is the only route | [`1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---`](1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---/README.md) | unknown; locally blocked: a junk event after a digit is missed by one visit, never met | not estimated: the dangerous window is approached (count 8 against 4 to 7) but not met in 20,000,000 rounds | blocked | low |
| a proof is the only route | [`1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---`](1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---/README.md) | unknown; locally blocked: a junk event after a digit is missed by one visit, never met | not estimated: the dangerous window is approached (count 8 against 4 to 7) but not met in 20,000,000 rounds | blocked | low |
| a proof is the only route | [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/README.md) | unknown; family siblings are blocked or receding at their halting arms | not estimated | blocked | low |
| a proof is the only route | [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---/README.md) | unknown; locally blocked like its twin: one unit from a halting arm 46,708 times in 10^9 macro steps, never on it | not estimated: deeper runs repeat the same blocked approach, and a halt would need a rare event the near misses do not see | blocked | medium |
| a proof is the only route | [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---/README.md) | unknown; locally blocked (twin's step map one unit from a halting arm 46,944 times in 10^9 macro steps, never on it) | not estimated: deeper runs repeat the same blocked approach | blocked | low |
| a proof is the only route | [`1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---`](1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1RA---/README.md) | unknown; family siblings are blocked or receding at their halting arms | not estimated | blocked | low |
| a proof is the only route | [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---`](1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0LD---/README.md) | unknown; family siblings are blocked or receding at their halting arms | not estimated | blocked | low |
| a proof is the only route | [`1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---`](1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1LD---/README.md) | unknown; family siblings are blocked or receding at their halting arms | not estimated | blocked | low |
| a proof is the only route | [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---/README.md) | unknown; locally blocked (twin's step map one unit from a halting arm 46,954 times in 10^9 macro steps, never on it) | not estimated: deeper runs repeat the same blocked approach | blocked | low |
| a proof is the only route | [`1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---`](1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---/README.md) | unknown; locally blocked like its twin: one unit from a halting arm 46,718 times in 10^9 macro steps, never on it | not estimated: deeper runs repeat the same blocked approach, and a halt would need a rare event the near misses do not see | blocked | medium |
| a proof is the only route | [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LA---/README.md) | unknown; one question with its twin 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1RC---, which is locally blocked: one unit from a halting arm 45,517 times in 10^9 macro steps, never on it | not estimated: deeper runs repeat the same blocked approach | blocked | low |
| a proof is the only route | [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---/README.md) | unknown; locally blocked: one unit from a halting arm 40,919 times in 10^9 macro steps, never on it (twin's figure) | not estimated: deeper runs repeat the same blocked approach, and a halt would need a rare event the near misses do not see | blocked | medium |
| a proof is the only route | [`1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---`](1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---/README.md) | unknown; locally blocked: 72 dirty stops in 15,000,000 rounds, all of the safe kind | not estimated: dirty stops come a few per million rounds, but none so far is of the dangerous kind | blocked | medium |
| a proof is the only route | [`1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---`](1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---/README.md) | unknown; locally blocked: E met two 0s inside the tape 285 times, after step 3.6*10^7 always in the same harmless surrounding, the fatal 1 0 0 E>0 never | not estimated: the particle model reaches 10^15 steps with no near miss of the halting kind | blocked | low |
| a proof is the only route | [`1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF`](1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF/README.md) | unknown; locally blocked: the only approach to the halt (where PR 93's machine halts) misses by one cell all 9 times to 3.04*10^7 fast steps | not estimated: deeper runs repeat the same blocked approach | blocked | medium |
| a proof is the only route | [`1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB`](1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB/README.md) | small, not quantified: a halt needs an odd-weight era, which no residue class of k below 2^64 produces | negligible: every trunk index k < 2^64 is already covered (27*2^64 eras, at least 6.7*10^59 steps), far beyond any direct run | power | medium |
| a proof is the only route | [`1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA`](1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA/README.md) | 0: never halts, by Javier De Jesus's Lean proof, compiled here (27 December 2026) | decided | n/a | high |
| a proof is the only route | [`1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---`](1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/README.md) | small: near misses thin out (stretch of 2 cells 158 times in 3*10^12 steps, only 60 more in the next 9.7*10^13; a halt needs 1) | negligible | receding | low |
| a proof is the only route | [`1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA`](1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA/README.md) | not quantified | unknown | receding | low |
| a proof is the only route | [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---/README.md) | small: the closest approaches recede; the shallow front, followed to left-end event 10^49.6, makes no new drift below 5,245,838 after event 10^4 (14 Dec) | negligible | receding | low |
| a proof is the only route | [`1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---`](1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_1LB---/README.md) | small: the closest approaches recede; the shallow front, followed to left-end event 10^55.9, makes no new drift below 221,595,690 after event 10^4 (14 Dec) | negligible | receding | low |
| a proof is the only route | [`1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---`](1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---/README.md) | 0: never halts, by busycoq's Rocq proof, compiled here (28 December 2026) | decided | n/a | high |
| a proof is the only route | [`1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA`](1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA/README.md) | small: the zone recedes from the right end | negligible | receding | medium |
| a proof is the only route | [`1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC`](1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC/README.md) | 0: never halts, by Eric Marion's Coq proof, compiled here (26 December 2026) | decided | n/a | high |
| a proof is the only route | [`1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE`](1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/README.md) | about 0 (structural, not proved) | negligible | regular | medium |
| a proof is the only route | [`1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA`](1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA/README.md) | about 0 (structural, not proved) | negligible | regular | medium |
| a proof is the only route | [`1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE`](1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE/README.md) | about 0 (structural, not proved) | negligible | regular | medium |
| a proof is the only route | [`1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE`](1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE/README.md) | about 0 (structural, not proved) | negligible | regular | medium |
| a proof is the only route | [`1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF`](1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF/README.md) | unknown | negligible | regular | low |
| a proof is the only route | [`1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA`](1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA/README.md) | about 0 (structural, not proved) | negligible | regular | low |
| a proof is the only route | [`1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA`](1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA/README.md) | about 0 (structural, not proved) | negligible | regular | medium |
| a proof is the only route | [`1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD`](1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD/README.md) | about 0 (structural, not proved) | negligible | regular | low |
| a proof is the only route | [`1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA`](1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/README.md) | small, not quantified | negligible | regular | medium |
| a proof is the only route | [`1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA`](1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/README.md) | small, not quantified | negligible | regular | medium |
| a proof is the only route | [`1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC`](1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC/README.md) | small (structural, not quantified) | negligible | regular | medium |
| a proof is the only route | [`1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE`](1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE/README.md) | small, not quantified: a halt needs a break of the gap-parity law, never seen | negligible | regular | medium |
| a proof is the only route | [`1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---`](1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---/README.md) | about 10^-8 or less (heuristic) | negligible | receding | low |
| a proof is the only route | [`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---`](1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/README.md) | about 10^-8 or less (heuristic) | negligible | receding | low |
| a proof is the only route | [`1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---`](1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---/README.md) | about 0 for structural reasons if nested runs always end like the one crossed so far | negligible | regular | medium |
| a proof is the only route | [`1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---`](1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---/README.md) | about 0 (structural, not proved) | negligible | regular | medium |
| a proof is the only route | [`1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---`](1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/README.md) | about 0 (structural, not proved) | negligible | regular | medium |
| a proof is the only route | [`1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE`](1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE/README.md) | small (structural, not quantified) | negligible | regular | low |
| a proof is the only route | [`1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---`](1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---/README.md) | about 0 for structural reasons on the observed run: the counter list never reaches an unmodelled sweep | negligible | regular | medium |
| a proof is the only route | [`1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---`](1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---/README.md) | small, not quantified | negligible | regular | medium |
| a proof is the only route | [`1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---`](1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/README.md) | about 0 for structural reasons (not proved) | negligible | regular | medium |
| a proof is the only route | [`1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---`](1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---/README.md) | about 0 (structural, not proved) | negligible | regular | medium |
| a proof is the only route | [`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---`](1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/README.md) | about 0 (structural, not proved) | negligible | regular | low |
| a proof is the only route | [`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---`](1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---/README.md) | about 0 (structural, not proved) | negligible | regular | low |
| a proof is the only route | [`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---`](1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---/README.md) | about 0 (structural, not proved) | negligible | regular | medium |
| a proof is the only route | [`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---`](1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---/README.md) | about 0 (structural, not proved) | negligible | regular | low |
| a proof is the only route | [`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---`](1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---/README.md) | about 0 (structural, not proved) | negligible | regular | low |
| a proof is the only route | [`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---`](1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---/README.md) | about 0 (structural, not proved) | negligible | regular | low |
| a proof is the only route | [`1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---`](1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---/README.md) | small (structural, not quantified) | negligible | regular | medium |
| a proof is the only route | [`1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---`](1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---/README.md) | about 0 for structural reasons if nested runs always end like the ones crossed so far | negligible | regular | medium |
| a proof is the only route | [`1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---`](1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---/README.md) | about 0 (structural, not proved) | negligible | regular | medium |
| a proof is the only route | [`1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA`](1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/README.md) | small (structural, not quantified) | negligible | regular | medium |
| a proof is the only route | [`1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE`](1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE/README.md) | small (structural, not quantified) | negligible | regular | low |
| a proof is the only route | [`1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---`](1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---/README.md) | 0: never halts, by busycoq's Rocq proof, compiled here (28 December 2026) | decided | n/a | high |
| a proof is the only route | [`1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB`](1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB/README.md) | small (structural, not quantified) | negligible | regular | low |
| a proof is the only route | [`1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---`](1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---/README.md) | 0: never halts, by busycoq's Rocq proof, compiled here (28 December 2026) | decided | n/a | high |
| a proof is the only route | [`1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---`](1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---/README.md) | about 10^-8 or less (heuristic) | negligible | receding | low |
| a proof is the only route | [`1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---`](1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---/README.md) | about 10^-8 or less (heuristic) | negligible | receding | low |
| a proof is the only route | [`1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---`](1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---/README.md) | small, not quantified: the end-layer model never reaches its halting pattern, even under adversarial parities | negligible | regular | high |
| a proof is the only route | [`1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---`](1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---/README.md) | small (structural, not quantified) | negligible | regular | low |
| a proof is the only route | [`1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---`](1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/README.md) | small, not quantified: every event kind met is a Lean lemma that cannot halt | negligible | regular | medium |
| a proof is the only route | [`1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---`](1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---/README.md) | 0: never halts, by busycoq's Rocq proof, compiled here (28 December 2026) | decided | n/a | high |
| a proof is the only route | [`1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---`](1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---/README.md) | small (structural, not quantified) | negligible | regular | low |
| a proof is the only route | [`1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD`](1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD/README.md) | about 0 for structural reasons (observed, not proved) | negligible | regular | medium |
| a proof is the only route | [`1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB`](1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB/README.md) | small: below about 1.5*10^-5 per round in random-start runs, not quantified for the real run | below about 2*10^-4 (about 16 more rounds for 100 times the steps, at under 1.5*10^-5 each) | regular | low |
| a proof is the only route | [`1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD`](1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/README.md) | small, not quantified: the far end has never come near a halting shape | negligible: the next change of the far end comes near 10^(7.97*10^7) steps, and after that about 5*10^85 far-end arrivals later | regular | low |
| a proof is the only route | [`1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC`](1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC/README.md) | small, not quantified: the far end has never come near a halting shape | negligible: the next change of the far end comes near 10^(7.97*10^7) steps, and after that about 5*10^85 far-end arrivals later | regular | low |
| a proof is the only route | [`1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---`](1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/README.md) | small, not quantified: the end-layer model never reaches its halting pattern, even under adversarial parities | negligible | regular | high |
| a proof is the only route | [`1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF`](1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF/README.md) | small (structural, not quantified) | small | regular | low |
| a proof is the only route | [`1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE`](1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE/README.md) | small (structural, not quantified) | small: the forecast passes the next two run-outs of the top timer without a halt | regular | medium |
| a proof is the only route | [`1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD`](1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD/README.md) | small (structural, not quantified) | small: the forecast from state B passes the first two run-outs of the top timer without a halt | regular | medium |
| a proof is the only route | [`1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF`](1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF/README.md) | small (structural, not quantified) | small: 3,000,000 macro steps never leave the 23 proved rules | regular | low |
| a proof is the only route | [`1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---`](1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---/README.md) | small, not quantified: the end-layer model never reaches its halting pattern, even under adversarial parities | negligible | regular | high |
| a proof is the only route | [`1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE`](1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE/README.md) | small (structural, not quantified) | small | regular | low |
| a proof is the only route | [`1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---`](1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---/README.md) | about 0 for structural reasons (not proved) | negligible | regular | medium |
| a proof is the only route | [`1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC`](1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC/README.md) | small, not quantified | negligible | regular | medium |
| a proof is the only route | [`1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---`](1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---/README.md) | small, not quantified | negligible | regular | low |
| a proof is the only route | [`1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA`](1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/README.md) | small (structural, not quantified) | small | regular | low |
| a proof is the only route | [`1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---`](1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---/README.md) | about 0 for structural reasons (not proved) | negligible | regular | medium |
| a proof is the only route | [`1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---`](1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---/README.md) | small (structural, not quantified) | negligible | regular | low |
| a proof is the only route | [`1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC`](1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC/README.md) | about 10^-(4.5*10^16) | negligible | exact | low |
| a proof is the only route | [`1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB`](1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB/README.md) | about 10^(-1.4*10^34) | negligible | exact | medium |
| a proof is the only route | [`1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE`](1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/README.md) | small (structural): the stack never matters, and the word fronts at failed ticks repeat exactly | negligible | word | low |
| a proof is the only route | [`1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---`](1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---/README.md) | small (structural): the stack never matters, and the word fronts at failed ticks come in two classes, 3 cells or more from a halting front | negligible | word | low |
| a proof is the only route | [`1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF`](1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF/README.md) | small: no stack and no word front of up to 30 cells halts at a failed tick | negligible | word | low |
| a proof is the only route | [`1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD`](1RB0LA_1RC---_1RD1RA_1LE1RF_1LC1LE_0RC0RD/README.md) | small: no stack and no word front of up to 30 cells halts at a failed tick | negligible | word | low |
| work out the model | [`1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---`](1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---/README.md) | 0: never halts, by busycoq's Rocq proof, compiled here (28 December 2026) | decided | n/a | high |
| work out the model | [`1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---`](1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---/README.md) | 0: never halts, by busycoq's Rocq proof, compiled here (28 December 2026) | decided | n/a | high |
| work out the model | [`1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD`](1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD/README.md) | about 1 if each wave has a fixed chance; that chance is unknown | unknown | coin | low |
| work out the model | [`1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC`](1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC/README.md) | unknown; at most about 3*10^-3 per S1 epoch if any digit string halts at all | below about 10^-2: 100 times the compute reaches only one or two more epochs | coin | low |
| work out the model | [`1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC`](1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC/README.md) | high if the depth front ever reaches the left end; when it does for 333 pairs is not known | not estimated: for 11 to 20 pairs the front has not reached the left end within 10^14 steps | coin | low |
| work out the model | [`1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE`](1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE/README.md) | not computed (perturbed Pascal list orbits fail at 0.5 to 1% per crossing; the real orbit has not) | unknown | coin | low |
| work out the model | [`1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---`](1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---/README.md) | not computed (perturbed Pascal list orbits fail at 0.5 to 1% per crossing; this orbit has no dangerous crossing in 10^6 list steps) | unknown | coin | low |
| work out the model | [`1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB`](1RB1RD_1LC1RA_---1LD_1LE0RA_1LF0LE_0RB0LB/README.md) | unknown; no scaled-down run halts (block cut to 2 to 5 words, frequent events, 5*10^6 visits) | negligible: the next event is about 2^1100 visits away | coin | low |
| work out the model | [`1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA`](1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA/README.md) | not quantified (looks small) | negligible | exact | low |
| work out the model | [`1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---`](1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---/README.md) | small but not quantified: a word must read past every separator to the top of the counter | low | exact | low |
| work out the model | [`1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE`](1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE/README.md) | no model yet (halting mechanism known) | unknown | exact | low |
| work out the model | [`1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---`](1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---/README.md) | not computed | unknown | exact | low |
| work out the model | [`1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD`](1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD/README.md) | not computed | unknown | exact | low |
| work out the model | [`1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD`](1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD/README.md) | not computed (small: a bad window gets rarer as timers grow) | unknown | exact | low |
| work out the model | [`1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---`](1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---/README.md) | not computed (small: a bad window gets rarer as timers grow) | unknown | exact | low |
| work out the model | [`1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC`](1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC/README.md) | no model yet (halting mechanism known) | unknown | exact | low |
| work out the model | [`1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB`](1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB/README.md) | not computed (small: a bad window gets rarer as timers grow) | unknown | exact | low |
| work out the model | [`1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---`](1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---/README.md) | unknown: the naive model says about 1 (about 1 expected hit per tenfold of map steps), but it predicted about 10 hits in the 6*10^10 map steps already run and none occurred | naive model about 0.8 for 100 times the compute; the observed zero makes that unreliable | power | low |
| work out the model | [`1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD`](1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD/README.md) | not quantified | not estimated | unknown | low |
| work out the model | [`1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE`](1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE/README.md) | not quantified | not estimated | unknown | low |
| work out the model | [`1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA`](1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/README.md) | no model yet | unknown | unknown | low |
| work out the model | [`1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA`](1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA/README.md) | not quantified | unknown | unknown | low |
| work out the model | [`1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA`](1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA/README.md) | no model yet | negligible: the disturbance front reaches the old zone only near d = 2,600 doublings (about 3*2^2600 sweeps), extrapolated | unknown | low |
| work out the model | [`1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA`](1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA/README.md) | no model yet | negligible: the old zone is frozen until the new zone eats a block of 403,835 letters; the front reaches it near d = 122,000 doublings (extrapolated) | unknown | low |
| work out the model | [`1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB`](1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB/README.md) | no model yet | negligible: the next arrival at the left end is a reset, not a halt, about 10^2500 sweeps away (extrapolated) | unknown | low |
| a proof is the only route | [`1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE`](1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE/README.md) | about 10^-32 or less (taken over from its partner table) | negligible | exact | medium |
| work out the model | [`1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF`](1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF/README.md) | no model yet (no halting residue combination identified; 100,000 reorganisations passed without one) | unknown | unknown | low |
| work out the model | [`1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC`](1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/README.md) | no model yet | unknown | unknown | low |
| work out the model | [`1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---`](1RB1RF_1RC0LD_1LB1RA_1RE1LE_0RC0LB_0RB---/README.md) | not quantified (small if any) | negligible | unknown | low |
| work out the model | [`1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB`](1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB/README.md) | no model yet | unknown | word | low |
| work out the model | [`1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF`](1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF/README.md) | no model yet | unknown | word | low |
| work out the model | [`1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD`](1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD/README.md) | not quantified (likely small) | negligible | word | low |
| work out the model | [`1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF`](1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF/README.md) | not quantified | unknown | word | low |
| work out the model | [`1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB`](1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/README.md) | not quantified (no near miss of either halting context in 2*10^10 steps) | negligible | word | low |
| work out the model | [`1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA`](1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA/README.md) | not quantified | not estimated | word | low |
| work out the model | [`1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF`](1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF/README.md) | not quantified | unknown | word | low |
| work out the model | [`1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA`](1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA/README.md) | not quantified | unknown | word | low |
| work out the model | [`1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD`](1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD/README.md) | not quantified | negligible | word | low |
| work out the model | [`1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---`](1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---/README.md) | not computed (far-end events are exponentially rare) | unknown | word | low |
| work out the model | [`1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA`](1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA/README.md) | unknown; at most of order 10^-2 per right-end event if events behaved like random words, with 8 events seen and none halting | none: the run is inside the eighth event's return sweep after wall visit 4.233*10^2237, and later events are further still | word | low |
| work out the model | [`1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA`](1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA/README.md) | unknown; at most of order 10^-2 per right-end event if events behaved like random words, with 7 events passed and none halting | none: the next right-end event cannot come before wall visit 10^(8.73*10^146) | word | low |
| work out the model | [`1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA`](1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA/README.md) | not quantified (probably small) | unknown | word | low |
| work out the model | [`1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE`](1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE/README.md) | not quantified (looks small) | low | unknown | low |
| work out the model | [`1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA`](1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA/README.md) | not quantified (looks small) | low | unknown | low |
| decode first | [`1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB`](1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB/README.md) | no model yet | negligible: collapses are passed by exact runs to 4.29*10^179 steps | unknown | low |
| decode first | [`1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD`](1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD/README.md) | no model yet | not estimated | unknown | medium |
| decode first | [`1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC`](1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA`](1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA/README.md) | no model yet | not estimated | unknown | medium |
| decode first | [`1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE`](1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE/README.md) | no model yet | not estimated | unknown | medium |
| decode first | [`1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC`](1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC/README.md) | no model yet | not estimated | unknown | medium |
| decode first | [`1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF`](1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC`](1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC/README.md) | no model yet | unknown | unknown | medium |
| a proof is the only route | [`1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC`](1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC/README.md) | below 10^-1000 | negligible | walk | medium |
| decode first | [`1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE`](1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE/README.md) | no model yet | not estimated | unknown | medium |
| decode first | [`1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA`](1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA`](1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA/README.md) | no model yet | not estimated (no model) | unknown | medium |
| decode first | [`1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB`](1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA`](1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---`](1RB0LA_0LC0RA_1LA1LD_1LC0LE_1RF0LF_0RB---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---`](1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA`](1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA/README.md) | no model yet | unknown | unknown | medium |
| a proof is the only route | [`1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE`](1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE/README.md) | below about 10^-14 | negligible | exact | medium |
| decode first | [`1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB`](1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA`](1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD`](1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---`](1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---/README.md) | no model yet | not estimated (no model) | unknown | medium |
| decode first | [`1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF`](1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/README.md) | no model yet | not estimated | unknown | medium |
| decode first | [`1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF`](1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF/README.md) | no model yet | not estimated | unknown | medium |
| decode first | [`1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA`](1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---`](1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---`](1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB`](1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB/README.md) | no model yet | not estimated (no model) | unknown | medium |
| decode first | [`1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---`](1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---`](1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA`](1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA/README.md) | no model yet | unknown | unknown | low |
| a proof is the only route | [`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---`](1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---/README.md) | about 10^-8 or less (heuristic) | negligible | receding | low |
| a proof is the only route | [`1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---`](1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---/README.md) | about 10^-8 or less (heuristic) | negligible | receding | low |
| a proof is the only route | [`1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`](1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---/README.md) | about 10^-32 or less (taken over from its partner table) | negligible | exact | medium |
| a proof is the only route | [`1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA`](1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA/README.md) | below 10^-800 (heuristic) | negligible | exact | medium |
| decode first | [`1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD`](1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD/README.md) | 0: never halts, by busycoq's Rocq proof, compiled here (28 December 2026) | decided | n/a | high |
| decode first | [`1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD`](1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1LD/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF`](1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF/README.md) | no model yet | not estimated | unknown | medium |
| decode first | [`1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA`](1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---`](1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---`](1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB`](1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB`](1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB/README.md) | no model yet | unknown | unknown | medium |
| a proof is the only route | [`1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF`](1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF/README.md) | about 10^-27,000 | negligible | walk | medium |
| decode first | [`1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE`](1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE/README.md) | 0: never halts, by SerbianKnifeFight's Coq proof, compiled here (29 December 2026) | decided | n/a | high |
| decode first | [`1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---`](1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD`](1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/README.md) | no model yet | negligible: the next forecast collapse is near 10^560 steps | unknown | low |
| decode first | [`1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC`](1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---`](1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC`](1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---`](1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF`](1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE`](1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---`](1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---/README.md) | no model yet | not estimated | unknown | medium |
| decode first | [`1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---`](1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---/README.md) | no model yet | unknown | unknown | medium |
| a proof is the only route | [`1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---`](1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---/README.md) | about 10^-8 or less (heuristic) | negligible | receding | low |
| decode first | [`1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF`](1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD`](1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF`](1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF/README.md) | no model yet | unknown | unknown | low |
| a proof is the only route | [`1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB`](1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB/README.md) | below 10^-1000 | negligible | walk | medium |
| a proof is the only route | [`1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD`](1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD/README.md) | below 10^-400 | negligible | exact | medium |
| decode first | [`1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF`](1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF`](1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---`](1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---`](1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC`](1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---`](1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB`](1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB/README.md) | 1: halts, proved in Lean here (28 December 2026) | decided | n/a | high |
| decode first | [`1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA`](1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB`](1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB`](1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC`](1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE`](1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA`](1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD`](1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD`](1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD/README.md) | the Pascal list question from EO [b, a, b, a] none 1 (Lean), shared with `1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---` | about 0 in that model | unlikely | low |
| a proof is the only route | [`1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---`](1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---/README.md) | about 10^-8 or less (heuristic) | negligible | receding | low |
| a proof is the only route | [`1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---`](1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---/README.md) | about 10^-8 or less (heuristic) | negligible | receding | low |
| a proof is the only route | [`1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---`](1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---/README.md) | about 10^-8 or less (heuristic) | negligible | receding | low |
| decode first | [`1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD`](1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD/README.md) | no model yet | not estimated (no model) | unknown | medium |
| decode first | [`1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---`](1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---/README.md) | no model yet | not estimated | unknown | medium |
| decode first | [`1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF`](1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF`](1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF`](1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF/README.md) | no model yet | not estimated (no model) | unknown | medium |
| a proof is the only route | [`1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---`](1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---/README.md) | about 10^-8 or less (heuristic) | negligible | receding | low |
| decode first | [`1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD`](1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA`](1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---`](1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---/README.md) | no model yet | not estimated | unknown | medium |
| decode first | [`1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF`](1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB`](1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC`](1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA`](1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC`](1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---`](1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---`](1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---`](1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA`](1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---`](1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---/README.md) | no model yet | not estimated (no model) | unknown | medium |
| decode first | [`1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC`](1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF`](1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF`](1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD1RF/README.md) | no model yet | not estimated (no model) | unknown | medium |
| decode first | [`1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC`](1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA`](1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA/README.md) | no model yet | not estimated (no model) | unknown | medium |
| decode first | [`1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB`](1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB`](1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB/README.md) | 0: never halts, by Javier De Jesus's Lean proof, compiled here (27 December 2026) | decided | n/a | high |
| decode first | [`1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC`](1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC`](1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---`](1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB`](1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB/README.md) | no model yet | not estimated | unknown | medium |
| decode first | [`1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---`](1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF`](1RB1LA_1RC0RF_1RD---_0LE1RB_---0LA_1LD1RF/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA`](1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---`](1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---`](1RB1LB_0RC0LD_1LD1RE_1RC0LA_1RD1RF_0RD---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE`](1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE/README.md) | no model yet | not estimated (no model) | unknown | medium |
| decode first | [`1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC`](1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---`](1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC`](1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---`](1RB1LC_1LA0RD_1LB1LF_1LE1RE_0LA0RB_0LB---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB`](1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB/README.md) | no model yet | not estimated (no model) | unknown | medium |
| a proof is the only route | [`1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB`](1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB/README.md) | about 10^-8 or less (heuristic) | negligible | receding | low |
| decode first | [`1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---`](1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC`](1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB`](1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD`](1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB`](1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB/README.md) | 0: never halts, by a complete search (26 December 2026) | decided | n/a | high |
| decode first | [`1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA`](1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB`](1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA`](1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`](1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`](1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA`](1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---`](1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---/README.md) | no model yet | unknown | unknown | low |
| a proof is the only route | [`1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC`](1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC/README.md) | 0: never halts, by BGGBacioiuC's Coq proof, compiled here (29 December 2026) | decided | n/a | high |
| decode first | [`1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---`](1RB1LE_0RC0RA_0RD1RF_1LD1LA_0LA0LE_0LB---/README.md) | 1: halts after about 4.8*10^20 steps, proved in Lean here (28 December 2026) | decided | n/a | high |
| decode first | [`1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD`](1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA`](1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---`](1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---`](1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA`](1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---`](1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE`](1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB`](1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB/README.md) | no model yet | not estimated (no model) | unknown | medium |
| decode first | [`1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF`](1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE`](1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1RE/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---`](1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---`](1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---/README.md) | no model yet | unknown | unknown | medium |
| a proof is the only route | [`1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC`](1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC/README.md) | below about 10^-200 | negligible | exact | low |
| decode first | [`1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC`](1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF`](1RB1RD_1LC---_1RF0LD_0RE1LC_1RA1RF_1RE0LF/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD`](1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB`](1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB/README.md) | no model yet | unknown | unknown | low |
| a proof is the only route | [`1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE`](1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE/README.md) | below 10^-800 (heuristic) | negligible | exact | medium |
| a proof is the only route | [`1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---`](1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---/README.md) | about 10^-19 or less (power-law extrapolation, rough) | none: the next number that could do it is more than 2*10^9 rebuilds away | power | low |
| a proof is the only route | [`1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC`](1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC/README.md) | well below 1% (rough) | negligible | word | low |
| a proof is the only route | [`1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB`](1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB/README.md) | far below 10^-100,000 (extrapolated) | negligible | exact | low |
| a proof is the only route | [`1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB`](1RB1LD_1LC0RC_0RF1RA_0LE1LA_1RC0LA_---0RB/README.md) | expected as small as for its sibling; not measured | negligible | exact | low |
| decode first | [`1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA`](1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---`](1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---/README.md) | no model yet | not estimated (no model) | unknown | medium |
| decode first | [`1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB`](1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---`](1RB1RE_1LC1RD_1LA1LC_0RA0RB_1RF0LE_1RA---/README.md) | no model yet | not estimated (no model) | unknown | medium |
| decode first | [`1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC`](1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF`](1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF/README.md) | no model yet | not estimated (no model) | unknown | medium |
| decode first | [`1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD`](1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD/README.md) | no model yet | unknown | unknown | medium |
| decode first | [`1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE`](1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---`](1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE`](1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE`](1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE/README.md) | no model yet | unknown | unknown | low |
| decode first | [`1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE`](1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE/README.md) | no model yet | not estimated (no model) | unknown | medium |
