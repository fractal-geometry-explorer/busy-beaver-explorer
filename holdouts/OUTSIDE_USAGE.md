# Which simulations and analyses use the outside reductions

Made by `tools/outside/usage.py`. It covers the machines that are open here and have a DeepMind reduction. What each outside source says about one machine is in that machine's `OUTSIDE.md`.

- 461 open machines have a DeepMind reduction.
- 224 of them have a program that matches the direct run: `outside/dm_map.lean` in their folder, or for 11 one in `tools/outside/counters/`.
- 87 reductions had long runs here before, 140 were run for the first time on 25 December 2026 (10 to 400 seconds each).
- 41 machines have a map we proved ourselves, which our analyses use instead.
- 154 reductions are neither run, nor replaced by a map of ours, nor cited in our own notes; 74 more are cited but not run. For most of them the file proves its rules without a step function we could extract.
- On 125 machines DeepMind's stated reach is more than ten times ours. They do not say how it was reached.
- A gap in steps does not always mean that DeepMind got further. Some of our models run far past the step count in the table, but our notes count those runs in rounds, overflows and the like. The column "in rounds" gives the largest such number found by a text search of the machine's page. Read the page before starting on a machine.

"Run here: deep" means 900 seconds of the step map (`holdouts/dm_stepmaps_deep.json`) or a word-run run; "short" is `tools/outside/runs.json` or `tools/outside/counters/runs.json`.

## Still ignored: not run, not cited, no map of our own

Ordered by how much further DeepMind says it got. On the first 56 that is more than ten times our depth in steps. Those without a number in rounds are the ones to start with.

| Machine | Runnable copy | Run here | Own proved map | Our deepest run in steps | Our models, in rounds | DeepMind's stated reach |
|---|---|---|---|---|---|---|
| `1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD` | no | no | no | 10^382.0 | - | 10^14,556 |
| `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA` | no | no | no | 10^350.2 | - | 10^13,855 |
| `1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA` | no | no | no | 10^17.8 | - | 10^4,448 |
| `1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA` | no | no | no | 10^11,595 | - | 10^15,627 |
| `1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC` | no | no | no | 10^14.3 | - | 10^3,358 |
| `1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB` | no | no | no | 10^14.1 | - | 10^3,303 |
| `1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---` | no | no | no | 10^139.4 | - | 10^1,421 |
| `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB` | no | no | no | 10^17.6 | - | 10^1,242 |
| `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` | no | no | no | 10^12.7 | - | 10^980.4 |
| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | no | no | no | 10^13.7 | - | 10^871.9 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---` | no | no | no | 10^9.6 | - | 10^853.1 |
| `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF` | no | no | no | 10^10.0 | 500,000 rounds | 10^762.6 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---` | no | no | no | 10^9.7 | - | 10^754.5 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---` | no | no | no | 10^9.6 | - | 10^696.7 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---` | no | no | no | 10^11.0 | - | 10^660.6 |
| `1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---` | no | no | no | 10^18.8 | 500,000 rounds | 10^657.4 |
| `1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE` | no | no | no | 10^15.2 | 14,082 turns | 10^549.1 |
| `1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC` | no | no | no | 10^10.7 | - | 10^533.9 |
| `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` | no | no | no | 10^17.0 | - | 10^532.6 |
| `1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA` | no | no | no | 10^9.9 | 1,500 overflows | 10^476.8 |
| `1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB` | no | no | no | 10^15.7 | 15,515 turns | 10^441.9 |
| `1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF` | no | no | no | 10^10.4 | - | 10^343.7 |
| `1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---` | no | no | no | 10^13.8 | - | 10^308.6 |
| `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---` | no | no | no | 10^10.5 | - | 10^295.1 |
| `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` | no | no | no | 10^128.8 | - | 10^397.1 |
| `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD` | no | no | no | 10^314.5 | 1,000,000 rounds | 10^573.3 |
| `1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---` | no | no | no | 10^11.0 | - | 10^265.9 |
| `1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---` | no | no | no | 10^135.8 | 7,000,000 sweeps | 10^378.2 |
| `1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---` | no | no | no | 10^10.9 | - | 10^188.1 |
| `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA` | no | no | no | 10^12.0 | - | 10^176.5 |
| `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` | no | no | no | 10^9.0 | - | 10^158.5 |
| `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` | no | no | no | 10^160.3 | - | 10^306.7 |
| `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---` | no | no | no | 10^137.7 | 7,000,000 sweeps | 10^282.8 |
| `1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---` | no | no | no | 10^16.4 | - | 10^146.7 |
| `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` | no | no | no | 10^149.8 | - | 10^277.0 |
| `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA` | no | no | no | 10^278.0 | - | 10^403.8 |
| `1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB` | no | no | no | 10^19.9 | - | 10^102.5 |
| `1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE` | no | no | no | 10^281.3 | - | 10^359.0 |
| `1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF` | no | no | no | 10^15.4 | 150,000 rounds | 10^92.2 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---` | no | no | no | 10^9.6 | - | 10^85.8 |
| `1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF` | no | no | no | 10^19.7 | - | 10^90.6 |
| `1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---` | no | no | no | 10^9.0 | 187,450 sweeps | 10^76.4 |
| `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE` | no | no | no | 10^13.3 | 226,517 sweeps | 10^79.0 |
| `1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---` | no | no | no | 10^13.5 | 5,692,991 sweeps | 10^76.0 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---` | no | no | no | 10^9.6 | - | 10^68.8 |
| `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` | no | no | no | 10^13.7 | - | 10^66.6 |
| `1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---` | no | no | no | 10^11.7 | - | 10^49.2 |
| `1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB` | no | no | no | 10^12.2 | - | 10^45.9 |
| `1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---` | no | no | no | 10^11.7 | - | 10^40.2 |
| `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---` | no | no | no | 10^15.1 | - | 10^30.7 |
| `1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---` | no | no | no | 10^17.1 | 30,932 turns | 10^28.5 |
| `1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---` | no | no | no | 10^17.1 | - | 10^28.5 |
| `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` | no | no | no | 10^10.0 | - | 10^19.6 |
| `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE` | no | no | no | 10^0.0 | - | 10^9.2 |
| `1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE` | no | no | no | 10^14.0 | 29,299 sweeps | 10^22.0 |
| `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC` | no | no | no | 10^10.2 | - | 10^15.9 |
| `1RB---_1RC0RA_1LD0RB_0LE0LC_1RE1LF_0RD0RB` | no | no | no | 10^18.1 | - | 10^17.6 |
| `1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD` | no | no | no | 10^11.0 | - | 10^10.4 |
| `1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD` | no | no | no | 10^18.2 | - | 10^14.9 |
| `1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---` | no | no | no | 10^22.4 | - | 10^19.1 |
| `1RB1RF_1LC0LB_1RE0LD_1LB0RF_0RA0RC_1RE---` | no | no | no | 10^33.0 | - | 10^29.5 |
| `1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF` | no | no | no | 10^10.0 | 20,209 turns | 10^2.7 |
| `1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_---0LE` | no | no | no | 10^10.3 | 8,281 laps | 10^2.9 |
| `1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD` | no | no | no | 10^10.7 | 1,200 sweeps | 10^2.6 |
| `1RB1RD_1LC0LC_0RD0LB_1RF0LE_0RD---_0RA1RC` | no | no | no | 10^10.7 | 1,200 sweeps | 10^2.4 |
| `1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC` | no | no | no | 10^9.8 | - | 10^0.9 |
| `1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB` | no | no | no | 10^15.0 | - | 10^5.9 |
| `1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC` | no | no | no | 10^10.8 | 30,000,000 rounds | 10^1.5 |
| `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` | no | no | no | 10^13.2 | 51,478 sweeps | 10^3.4 |
| `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF` | no | no | no | 10^13.4 | 51,488 sweeps | 10^3.5 |
| `1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---` | no | no | no | 10^16.0 | - | 10^6.0 |
| `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` | no | no | no | 10^13.7 | 42,006 sweeps | 10^3.7 |
| `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` | no | no | no | 10^12.7 | - | 10^2.7 |
| `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` | no | no | no | 10^13.6 | - | 10^3.3 |
| `1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB` | no | no | no | 10^10.3 | - | not given |
| `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` | no | no | no | 10^13.3 | - | 10^2.7 |
| `1RB0LE_1RC0RE_1RD0RA_1RE1LC_0LA0RF_1LE---` | no | no | no | 10^13.0 | - | 10^2.4 |
| `1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---` | no | no | no | 10^16.0 | - | 10^5.4 |
| `1RB---_0RC0LA_1LD0RB_1LE1LD_1LF0LC_1LB1RE` | no | no | no | 10^13.0 | - | 10^2.4 |
| `1RB1RA_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` | no | no | no | 10^13.0 | - | 10^2.3 |
| `1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---` | no | no | no | 10^13.0 | - | 10^2.2 |
| `1RB---_0RC0LA_1LD0RB_1LE0LB_1LF0LC_1LB1RE` | no | no | no | 10^13.0 | - | 10^2.2 |
| `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` | no | no | no | 10^14.4 | 8,388,608 sweeps | 10^3.5 |
| `1RB0LE_0RC0RA_1LC1RD_0LB0LE_1LA0LF_1LE---` | no | no | no | 10^29.9 | - | 10^19.0 |
| `1RB0RD_1RC0RE_1RD1LB_0LE0RF_1RA0LD_1LD---` | no | no | no | 10^13.0 | - | 10^2.1 |
| `1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE` | no | no | no | 10^22.8 | - | 10^11.4 |
| `1RB0LA_0RC1LF_0RD0LA_1LD0LE_1RB1LF_---1LA` | no | no | no | 10^11.7 | 65,536 rounds | not given |
| `1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC` | no | no | no | 10^40.8 | 8,253 sweeps | 10^28.6 |
| `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` | no | no | no | 10^15.0 | 16,739,224 sweeps | 10^2.6 |
| `1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---` | no | no | no | 10^15.0 | - | 10^2.5 |
| `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB` | no | no | no | 10^21.7 | 20,000,000,000 rounds | 10^9.2 |
| `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` | no | no | no | 10^15.5 | 29,830,411 sweeps | 10^2.9 |
| `1RB1RA_1LC1RE_---0LD_1LE1LD_0RA0LF_1LF0LB` | no | no | no | 10^13.7 | - | 10^0.8 |
| `1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC` | no | no | no | 10^13.0 | - | not given |
| `1RB1RA_0LC0RF_1LD1LC_1RE1LB_---0RA_1RF0RD` | no | no | no | 10^13.8 | - | 10^0.8 |
| `1RB0LC_1LA0RD_0RB0LF_1RA1RE_1RC---_1LC0LB` | no | no | no | 10^25.0 | - | 10^12.0 |
| `1RB1LD_0RC0RF_1LC0LA_0LE1LD_1LA---_0RB0LF` | no | no | no | 10^20.9 | - | 10^7.4 |
| `1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---` | no | no | no | 10^25.0 | - | 10^6.4 |
| `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1RA1LC_---1LA` | no | no | no | 10^39.2 | 10,000,000,000 sweeps | 10^17.3 |
| `1RB1LD_1RC0RC_1LD1RB_1LF0LE_0LA1LE_---1LB` | no | no | no | 10^39.2 | 10,000,000,000 sweeps | 10^16.2 |
| `1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC` | no | no | no | 10^31.0 | - | 10^3.2 |
| `1RB1RC_1LC0RC_0RA0LD_0LE---_0LF1LD_1LC1LE` | no | no | no | 10^41.0 | - | 10^12.9 |
| `1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---` | no | no | no | 10^177.4 | 10,000,000,000 sweeps | 10^141.1 |
| `1RB1LF_0RC1RC_1LD0RD_0LE0LA_1RA0LB_---1LD` | no | no | no | 10^246.1 | - | 10^126.8 |
| `1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE` | no | no | no | 10^262.9 | 1,000,000 rounds | 10^105.1 |
| `1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---` | no | no | no | 10^469.9 | - | 10^42.5 |
| `1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD` | no | no | no | 10^640.5 | 1,000,000 sweeps | 10^189.2 |
| `1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF` | no | no | no | 10^706.8 | - | 10^191.8 |
| `1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD` | no | no | no | 10^1,000 | - | 10^475.6 |
| `1RB---_0RC0LA_1LD0RB_1LE0LF_1RC1LF_0LC0LB` | no | no | no | 10^640.3 | 1,000,000 sweeps | 10^83.1 |
| `1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD` | no | no | no | 10^909.9 | - | 10^300.3 |
| `1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA` | no | no | no | 10^996.8 | 10,000,000 sweeps | 10^44.2 |
| `1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF` | no | no | no | 10^1,520 | - | 10^180.6 |
| `1RB1LD_1LC0RE_1LA0LD_0LB0LE_0RB0LF_1RE---` | no | no | no | 10^1,900 | 3,623 sweeps | 10^175.8 |
| `1RB1LD_0LC1RC_1RA1RD_1LE0RB_---1LF_0LC0LA` | no | no | no | 10^2,320 | 27,330 turns | 10^554.3 |
| `1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD` | no | no | no | 10^2,000 | 5,432 sweeps | 10^209.5 |
| `1RB1RD_1RC1LD_0LA1RA_1LE0RC_---1LF_0LA0LB` | no | no | no | 10^2,430 | 4,000,000 rounds | 10^515.8 |
| `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB---` | no | no | no | 10^2,279 | 6,000 rounds | 10^78.3 |
| `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---` | no | no | no | 10^2,356 | 6,000 rounds | 10^92.0 |
| `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---` | no | no | no | 10^2,344 | 6,000 rounds | 10^71.4 |
| `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---` | no | no | no | 10^2,376 | 133,716 rounds | 10^76.2 |
| `1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---` | no | no | no | 10^2,449 | 6,000 rounds | 10^111.7 |
| `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---` | no | no | no | 10^2,425 | 6,000 rounds | 10^83.7 |
| `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LC1RF_0RB---` | no | no | no | 10^2,450 | 6,000 rounds | 10^104.9 |
| `1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---` | no | no | no | 10^2,467 | 6,000 rounds | 10^120.3 |
| `1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB` | no | no | no | 10^2,498 | 6,000 rounds | 10^67.8 |
| `1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE` | no | no | no | 10^4,000 | - | 10^337.9 |
| `1RB1LC_1LC0RD_0LE1LA_---1RA_1RF0LA_0RF0RB` | no | no | no | 10^6,130 | - | 10^1,687 |
| `1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA` | no | no | no | 10^4,625 | - | 10^52.8 |
| `1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC` | no | no | no | 10^21,041 | 136,198,641 sweeps | 10^16,421 |
| `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC` | no | no | no | 10^4,920 | 5,148 sweeps | 10^59.3 |
| `1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---` | no | no | no | 10^5,835 | - | 10^632.9 |
| `1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---` | no | no | no | 10^5,723 | 10,000,000 sweeps | 10^293.6 |
| `1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB` | no | no | no | 10^20,673 | - | 10^3,860 |
| `1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---` | no | no | no | 10^21,241 | - | 10^3,865 |
| `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA` | no | no | no | 10^22,057 | 25,419 turns | 10^2,321 |
| `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---` | no | no | no | 10^22,682 | - | 10^753.5 |
| `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` | no | no | no | 10^24,484 | - | 10^2,498 |
| `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---` | no | no | no | 10^26,210 | - | 10^617.1 |
| `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA` | no | no | no | 10^26,605 | - | 10^176.2 |
| `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE` | no | no | no | 10^27,878 | - | 10^147.0 |
| `1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | no | no | no | 10^51,839 | 84,000,000 rounds | 10^7,365 |
| `1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA` | no | no | no | 10^113,280 | 100,000 rounds | 10^50,314 |
| `1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---` | no | no | no | 10^70,169 | 205,632 overflows | 10^46.9 |
| `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---` | no | no | no | 10^78,596 | - | 10^5,826 |
| `1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA` | yes | no | no | 10^91,568 | 10,000,000 epochs | 10^7,486 |
| `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` | no | no | no | 10^90,539 | - | 10^5,029 |
| `1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---` | no | no | no | 10^324,704 | 8,000 epochs | 10^117,785 |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---` | no | no | no | 10^324,380 | 61,963 phases | 10^104,813 |
| `1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---` | no | no | no | 10^301,751 | 100,000,000 phases | 10^62,177 |
| `1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---` | no | no | no | 10^322,059 | 37,692 epochs | 10^62,037 |
| `1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA` | no | no | no | 10^299,748 | 100,000,000 phases | 10^9,822 |
| `1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---` | no | no | no | 10^299,821 | 100,000,000 phases | 10^9,093 |
| `1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB` | no | no | no | 10^1,000,003 | - | 10^1,261 |

## Cited but not run

| Machine | Runnable copy | Run here | Own proved map | Our deepest run in steps | Our models, in rounds | DeepMind's stated reach |
|---|---|---|---|---|---|---|
| `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` | no | no | no | 10^13.5 | 16,598 turns | 10^32.1 |
| `1RB---_0RC1RD_1LA0LA_1LE0RB_1LF1LE_1LC0LD` | no | no | no | 10^10.1 | - | 10^1.6 |
| `1RB---_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA` | no | no | no | 10^13.0 | - | 10^1.1 |
| `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA` | no | no | no | 10^21.8 | - | 10^2,469 |
| `1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD` | no | no | no | 10^324,389 | 3,000 phases | 10^81,275 |
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF` | no | no | no | 10^18.5 | - | 10^0.7 |
| `1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF` | no | no | no | 10^18.0 | - | 10^1.0 |
| `1RB0LB_1RC1LE_1LD0RF_---1LB_0LA0LC_1LB1RA` | no | no | no | 10^9.7 | - | not given |
| `1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA` | no | no | no | 10^10.2 | - | 10^1.3 |
| `1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB` | no | no | no | 10^59.8 | - | 10^13.8 |
| `1RB0LC_1LC0RF_1LD1RC_1LA0RE_1LB1RD_---0RD` | no | no | no | 10^13.0 | - | 10^1.6 |
| `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---` | no | no | no | 10^2,091 | 6,000 rounds | 10^78.4 |
| `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` | no | no | no | 10^22.0 | - | 10^10.2 |
| `1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA0RF` | no | no | no | 10^7,751 | - | 10^130.1 |
| `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` | no | no | no | 10^13.4 | 16,598 turns | 10^38.4 |
| `1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC` | no | no | no | 10^10.4 | - | 10^2.3 |
| `1RB0LE_0RC---_1RD0LA_1RE0RA_1LC0LF_0RC1LC` | no | no | no | 10^15.8 | - | 10^8.3 |
| `1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF` | no | no | no | 10^10.5 | 11,250 rounds | 10^3.0 |
| `1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---` | no | no | no | 10^24.6 | 10,000,000,000 rounds | 10^8.2 |
| `1RB0LE_1RC1RF_1RD0RA_1LE0RC_1LC0LD_0RD---` | no | no | no | 10^2,573 | - | 10^55.7 |
| `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` | no | no | no | 10^13.3 | 23,762 laps | 10^23.8 |
| `1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD` | no | no | no | 10^19.2 | - | 10^49.0 |
| `1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD` | no | no | no | 10^611.4 | - | 10^93.9 |
| `1RB0LF_1LC1RF_---1LD_0LE0LB_0RA0LA_0RA1RB` | no | no | no | 10^986.0 | - | 10^273.5 |
| `1RB0LF_1RC1RB_1RD0RA_1RE0RE_1LF---_0LD1LA` | no | no | no | 10^10.1 | - | 10^1.7 |
| `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RA1LB` | no | no | no | 10^13.2 | - | 10^4.6 |
| `1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB` | no | no | no | 10^16.0 | 2,727 turns | 10^11.2 |
| `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA` | no | no | no | 10^17.1 | - | 10^11.3 |
| `1RB0RB_1LC---_0LA1LD_1RE0LC_1RF1RE_1RA0RD` | no | no | no | 10^10.0 | - | 10^1.6 |
| `1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC` | no | no | no | 10^16.0 | - | 10^8.7 |
| `1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---` | no | no | no | 10^2,602 | 6,000 rounds | 10^90.3 |
| `1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD` | no | no | no | 10^13.0 | 406,479 turns | not given |
| `1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF` | no | no | no | 10^11.2 | - | not given |
| `1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE` | no | no | no | 10^15.0 | - | 10^2.6 |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` | no | no | no | 10^13.3 | 13,903 turns | 10^33.3 |
| `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` | no | no | no | 10^299,809 | 100,000,000 phases | 10^40,443 |
| `1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---` | no | no | no | 10^176.9 | 3,400 rebuilds | 10^123.8 |
| `1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA` | no | no | no | 10^333.2 | - | 10^332.1 |
| `1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF` | no | no | no | 10^10.1 | - | 10^1.8 |
| `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD` | no | no | no | 10^110,013 | 2,009 phases | 10^5,411 |
| `1RB0RF_0LC---_1LD1LC_1RE0LA_1RA1RD_0RD0RF` | no | no | no | 10^7,768 | - | 10^119.3 |
| `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA` | no | no | no | 10^14.3 | 40,753 turns | 10^12.3 |
| `1RB0RF_1LC0RD_1LA0LD_1LE0RA_0LB---_0LB1RB` | no | no | no | 10^15.9 | - | 10^8.2 |
| `1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA` | no | no | no | 10^11.8 | - | 10^1.1 |
| `1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB` | no | no | no | 10^13.7 | - | 10^1.9 |
| `1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC` | no | no | no | 10^22.9 | - | 10^38.8 |
| `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC` | no | no | no | 10^130.7 | - | 10^547.5 |
| `1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD` | no | no | no | 10^14.3 | 3,000 turns | 10^12.4 |
| `1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA` | no | no | no | 10^186,095 | 3,000 rounds | 10^15,070 |
| `1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB` | no | no | no | 10^10.6 | - | 10^10.0 |
| `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---` | no | no | no | 10^283.0 | 6,376 turns | 10^1,068 |
| `1RB1LD_1RC0LE_1LA1RE_0LF1LA_1RB0RB_---0LB` | no | no | no | 10^16.8 | 100,000,000 turns | 10^8.2 |
| `1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB` | no | no | no | 10^21.5 | - | 10^9.8 |
| `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF` | no | no | no | 10^7,765 | - | 10^138.7 |
| `1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB` | no | no | no | 10^13.0 | 100,000,000 turns | 10^2.7 |
| `1RB1RA_1RC---_1RD0LD_1LE1RF_0RA1LD_0RC0LC` | no | no | no | 10^13.0 | - | 10^5.4 |
| `1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC` | no | no | no | 10^14.2 | - | 10^31.7 |
| `1RB1RA_1RC0RF_1RD0RD_1LE---_0LC1LF_1RA0LE` | no | no | no | 10^10.1 | - | 10^1.9 |
| `1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB` | no | no | no | 10^49.4 | - | 10^17.9 |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC` | no | no | no | 10^15.4 | 19,000 sweeps | 10^4.9 |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RE` | no | no | no | 10^18.9 | - | 10^5.2 |
| `1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD` | no | no | no | 10^73.4 | - | 10^57.6 |
| `1RB1RC_1RC1RB_1LD0RA_1LE1LD_1LF0LC_0LA---` | no | no | no | 10^10.1 | - | 10^2.4 |
| `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` | no | no | no | 10^22.0 | - | 10^9.2 |
| `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD` | no | no | no | 10^19.3 | - | 10^60.5 |
| `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA` | no | no | no | 10^16.0 | - | 10^11.8 |
| `1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC---` | no | no | no | 10^177.7 | - | 10^140.6 |
| `1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB` | no | no | no | 10^13.0 | 11,584 sweeps | not given |
| `1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA` | no | no | no | 10^13,190 | 6,934,011 rounds | 10^4,330 |
| `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF` | no | no | no | 10^9.0 | - | 10^120.0 |
| `1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC` | no | no | no | 10^15.0 | - | 10^2.7 |
| `1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA` | no | no | no | 10^13.3 | - | 10^38.5 |
| `1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---` | no | no | no | 10^11.2 | 1,651 rounds | 10^29.8 |
| `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` | no | no | no | 10^110,444 | - | 10^5,480 |

## DeepMind's stated reach is more than ten times ours

| Machine | Runnable copy | Run here | Own proved map | Our deepest run in steps | Our models, in rounds | DeepMind's stated reach |
|---|---|---|---|---|---|---|
| `1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC` | yes | short | no | 10^17.4 | - | 10^1,796,808 |
| `1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---` | yes | short | no | 10^2,368 | 100,000,000 rebuilds | 10^1,125,544 |
| `1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE` | yes | short | yes | 10^30,105 | 1,000,000 rounds | 10^108,738 |
| `1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE` | yes | short | yes | 10^4,117 | - | 10^40,749 |
| `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` | yes | short | yes | 10^9,603 | - | 10^38,315 |
| `1RB0RE_0RC0RF_1LD1RA_1RE0LD_0LB1RC_1LE---` | no | deep | no | 10^5,425 | - | 10^28,090 |
| `1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD` | yes | short | no | 10^18,468 | - | 10^38,609 |
| `1RB0LE_1RC---_0RD0RE_1LE0RB_0LA0LF_0RC0LD` | no | no | no | 10^382.0 | - | 10^14,556 |
| `1RB0LD_0RC0RF_1LD0RB_1LE---_0LA0LB_0LE0RA` | no | no | no | 10^350.2 | - | 10^13,855 |
| `1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE` | yes | short | yes | 10^20,372 | - | 10^29,511 |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` | yes | deep | no | 10^10.3 | - | 10^8,368 |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---` | yes | deep | no | 10^10.3 | - | 10^6,229 |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` | yes | deep | no | 10^10.3 | - | 10^4,996 |
| `1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA` | no | no | no | 10^17.8 | - | 10^4,448 |
| `1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB` | no | no | yes | 10^1,051 | 40,000 epochs | 10^5,304 |
| `1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA` | no | no | no | 10^11,595 | - | 10^15,627 |
| `1RB---_1LC0LD_1RD0LB_0RF1RE_1RF0RA_0LE0RC` | no | no | no | 10^14.3 | - | 10^3,358 |
| `1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB` | no | no | no | 10^14.1 | - | 10^3,303 |
| `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA` | no | no | no | 10^21.8 | - | 10^2,469 |
| `1RB0RC_1RC1RA_1LD0RA_0LE1RA_---1LF_1RB0LF` | yes | deep | no | 10^36.0 | - | 10^2,028 |
| `1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD` | yes | deep | no | 10^11.6 | 100,000 phases | 10^1,745 |
| `1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC` | yes | short | no | 10^188.2 | - | 10^1,582 |
| `1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---` | no | no | no | 10^139.4 | - | 10^1,421 |
| `1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB` | no | no | no | 10^17.6 | - | 10^1,242 |
| `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` | no | deep | no | 10^86.0 | - | 10^1,264 |
| `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` | no | no | no | 10^12.7 | - | 10^980.4 |
| `1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---` | yes | short | no | 10^124.1 | 19,437,497,185 rounds | 10^1,081 |
| `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` | no | no | no | 10^13.7 | - | 10^871.9 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LC---` | no | no | no | 10^9.6 | - | 10^853.1 |
| `1RB1RD_1LC0RF_1LD0LB_1RE0RB_---1RA_0LA1RC` | yes | deep | no | 10^10.7 | - | 10^853.8 |
| `1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---` | yes | deep | no | 10^165.5 | 3,792 rebuilds | 10^998.7 |
| `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---` | no | no | no | 10^283.0 | 6,376 turns | 10^1,068 |
| `1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA` | yes | deep | no | 10^10.7 | - | 10^764.2 |
| `1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF` | no | no | no | 10^10.0 | 500,000 rounds | 10^762.6 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---` | no | no | no | 10^9.7 | - | 10^754.5 |
| `1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA` | yes | deep | no | 10^219.0 | - | 10^906.2 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---` | no | no | no | 10^9.6 | - | 10^696.7 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---` | no | no | no | 10^11.0 | - | 10^660.6 |
| `1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC---` | no | no | no | 10^18.8 | 500,000 rounds | 10^657.4 |
| `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---` | yes | deep | no | 10^10.3 | - | 10^573.6 |
| `1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC` | yes | short | no | 10^354.0 | - | 10^901.1 |
| `1RB1RA_1LC0RB_1LE0LD_0LB1LD_0RA0LF_---0RE` | no | no | no | 10^15.2 | 14,082 turns | 10^549.1 |
| `1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC` | no | no | no | 10^10.7 | - | 10^533.9 |
| `1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC` | no | no | no | 10^17.0 | - | 10^532.6 |
| `1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---` | yes | short | no | 10^19.5 | - | 10^500.4 |
| `1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA` | no | no | no | 10^9.9 | 1,500 overflows | 10^476.8 |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---` | yes | deep | no | 10^10.3 | - | 10^438.7 |
| `1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB` | no | no | no | 10^15.7 | 15,515 turns | 10^441.9 |
| `1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC` | no | no | no | 10^130.7 | - | 10^547.5 |
| `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB` | yes | deep | no | 10^70.1 | - | 10^425.3 |
| `1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF` | no | no | no | 10^10.4 | - | 10^343.7 |
| `1RB0LC_1LA0RD_0LD1LF_0RE0RA_1LB1RE_0LB---` | no | no | no | 10^13.8 | - | 10^308.6 |
| `1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---` | no | no | no | 10^10.5 | - | 10^295.1 |
| `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` | no | no | no | 10^128.8 | - | 10^397.1 |
| `1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD` | no | no | no | 10^314.5 | 1,000,000 rounds | 10^573.3 |
| `1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE---` | no | no | no | 10^11.0 | - | 10^265.9 |
| `1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---` | no | no | no | 10^135.8 | 7,000,000 sweeps | 10^378.2 |
| `1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---` | yes | short | no | 10^15.2 | - | 10^254.3 |
| `1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB` | yes | short | no | 10^27.6 | - | 10^265.6 |
| `1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---` | yes | short | no | 10^12.5 | 4,808,736 rounds | 10^249.0 |
| `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0RB---` | yes | deep | no | 10^251.1 | 253,768 sweeps | 10^434.5 |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0RE---` | yes | deep | no | 10^248.2 | - | 10^428.4 |
| `1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---` | no | no | no | 10^10.9 | - | 10^188.1 |
| `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` | no | deep | no | 10^78.0 | - | 10^246.0 |
| `1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA` | no | no | no | 10^12.0 | - | 10^176.5 |
| `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA` | yes | short | no | 10^29.8 | - | 10^188.3 |
| `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` | no | no | no | 10^9.0 | - | 10^158.5 |
| `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` | no | no | no | 10^160.3 | - | 10^306.7 |
| `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---` | no | no | no | 10^137.7 | 7,000,000 sweeps | 10^282.8 |
| `1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE` | yes | short | no | 10^10.5 | 2,500 rounds | 10^152.3 |
| `1RB0LC_0RC0RB_1LD0RE_0LE1LF_1LA0LB_0LD---` | yes | deep | no | 10^242.8 | 253,757 sweeps | 10^384.0 |
| `1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---` | no | no | no | 10^16.4 | - | 10^146.7 |
| `1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---` | yes | deep | no | 10^10.3 | - | 10^138.4 |
| `1RB0LC_1LC0RB_0LE1LD_1LB1LA_0RA1LF_0LA---` | no | no | no | 10^149.8 | - | 10^277.0 |
| `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA` | no | no | no | 10^278.0 | - | 10^403.8 |
| `1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA` | yes | short | no | 10^18.3 | 57,907 levels | 10^134.4 |
| `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF` | no | no | no | 10^9.0 | - | 10^120.0 |
| `1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB` | no | no | no | 10^19.9 | - | 10^102.5 |
| `1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE` | no | no | no | 10^281.3 | - | 10^359.0 |
| `1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF` | no | no | no | 10^15.4 | 150,000 rounds | 10^92.2 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---` | no | no | no | 10^9.6 | - | 10^85.8 |
| `1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA` | yes | deep | no | 10^10.0 | - | 10^86.2 |
| `1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF` | no | no | no | 10^19.7 | - | 10^90.6 |
| `1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---` | no | no | no | 10^9.0 | 187,450 sweeps | 10^76.4 |
| `1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE` | no | no | no | 10^13.3 | 226,517 sweeps | 10^79.0 |
| `1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---` | yes | short | no | 10^11.0 | - | 10^75.2 |
| `1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---` | no | no | no | 10^13.5 | 5,692,991 sweeps | 10^76.0 |
| `1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD` | yes | short | no | 10^15.4 | - | 10^75.8 |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---` | no | no | no | 10^9.6 | - | 10^68.8 |
| `1RB---_0RC0RF_0RD0RA_1RE0LB_1LF0LE_1RC0LE` | no | no | no | 10^13.7 | - | 10^66.6 |
| `1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD` | yes | short | yes | 10^3,513 | 9,500 rounds | 10^3,562 |
| `1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---` | yes | deep | no | 10^14.1 | - | 10^60.7 |
| `1RB---_0RC1RC_1RD0LE_1RE0RB_1LF0RA_1LC1LF` | yes | deep | no | 10^14.8 | - | 10^57.3 |
| `1RB0RF_0LC1LB_1RD1LA_1RE0LC_0RA1RD_---0RC` | yes | deep | no | 10^9.0 | - | 10^50.6 |
| `1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE---` | yes | deep | no | 10^15.0 | - | 10^56.4 |
| `1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD` | no | no | no | 10^19.3 | - | 10^60.5 |
| `1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---` | no | no | no | 10^11.7 | - | 10^49.2 |
| `1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB` | no | no | no | 10^12.2 | - | 10^45.9 |
| `1RB---_1RC1RF_1LD1RE_1LB1LD_0RB0RC_1RA0LF` | yes | short | no | 10^11.0 | - | 10^42.7 |
| `1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD` | no | no | no | 10^19.2 | - | 10^49.0 |
| `1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---` | no | no | no | 10^11.7 | - | 10^40.2 |
| `1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA` | yes | short | no | 10^10.6 | - | 10^37.6 |
| `1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA` | no | no | no | 10^13.3 | - | 10^38.5 |
| `1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---` | no | no | no | 10^13.4 | 16,598 turns | 10^38.4 |
| `1RB0RE_1LC0RA_0LD1LB_1LA1LF_0LB0RD_0LB---` | no | no | no | 10^13.3 | 13,903 turns | 10^33.3 |
| `1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE` | yes | short | no | 10^9.8 | - | 10^29.0 |
| `1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC` | no | no | no | 10^13.5 | 16,598 turns | 10^32.1 |
| `1RB1RF_1LC0RE_1LE1LD_1RE0LC_1RA1RA_1RD---` | no | no | no | 10^11.2 | 1,651 rounds | 10^29.8 |
| `1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC` | no | no | no | 10^14.2 | - | 10^31.7 |
| `1RB0RD_1LC0RA_1LF1LD_0RE0LC_---1LB_1RB1RC` | yes | short | no | 10^15.9 | 8,072,508,823 sweeps | 10^32.9 |
| `1RB1RE_1LC1LA_1RA0LD_1LC0LE_0LF0RA_---1RC` | yes | short | no | 10^16.0 | 2,000,000 sweeps | 10^32.4 |
| `1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC` | no | no | no | 10^22.9 | - | 10^38.8 |
| `1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---` | no | no | no | 10^15.1 | - | 10^30.7 |
| `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA` | yes | deep | no | 10^15.9 | - | 10^29.1 |
| `1RB0LE_0RC0RA_1RD1RF_1LA0LD_1LD0RF_1RB---` | no | no | no | 10^17.1 | 30,932 turns | 10^28.5 |
| `1RB0LF_1RC0RB_1LD0RA_0LE0LC_1LB1LF_1LD---` | no | no | no | 10^17.1 | - | 10^28.5 |
| `1RB0LF_0LC1LB_0RD1LA_1RE0RA_---1RD_1RC1LF` | no | no | no | 10^13.3 | 23,762 laps | 10^23.8 |
| `1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA` | yes | deep | no | 10^10.0 | - | 10^20.2 |
| `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` | no | no | no | 10^10.0 | - | 10^19.6 |
| `1RB0RE_1LC0RA_1LA1LD_1LA---_0RF0LB_0LD1RE` | no | no | no | 10^0.0 | - | 10^9.2 |
| `1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD` | yes | deep | no | 10^11.7 | - | 10^20.4 |
| `1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE` | no | no | no | 10^14.0 | 29,299 sweeps | 10^22.0 |
| `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC` | no | no | no | 10^10.2 | - | 10^15.9 |
| `1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB` | yes | deep | no | 10^16.8 | - | 10^21.9 |
| `1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB` | yes | deep | no | 10^15.9 | 1,000,000 sweeps | 10^17.0 |
