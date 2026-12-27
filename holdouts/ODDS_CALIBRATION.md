# Do the halting odds predict anything? (21 December 2026)

Brainstorm item 27 of 21 December. Every open holdout got a heuristic `halting_odds` row between 6 and 8 December
([HALTING_ODDS.md](HALTING_ODDS.md), `tools/halting-odds/`). Since then, 22 of those machines have been decided. This
page checks each verdict against the row the machine had *before* its decision, and asks whether the odds are worth
ranking by. Script: [`tools/halting-odds/calibrate.py`](../tools/halting-odds/calibrate.py), output:
[`odds_calibration.json`](odds_calibration.json).

**Sources of the predictions:** `odds_data.py` (6 December) and `odds_nearmiss.py` (7 December) at this repository's
first commit, the 374-row table of `HALTING_ODDS.md` (8 December) at the same commit, and every later version of each
`status.json` while its decision was still open. **Decisions** come from `progress.json` (date of the first proof).

## Short answer

- **No prediction was wrong.** No machine with odds near 1 was proved never to halt, and no machine with small odds
  halted.
- **The numbers themselves are untested.** None of the 22 decided machines had a numeric `log10_p_ever`. The 20
  non-halters had "small", "about 0 (structural)", "no model yet", or a bound of 10^-(10^16) or less. The 2 halters
  had "no model yet". So the decisions can't tell whether a row saying 10^-38 is better calibrated than one saying
  10^-900.
- **The target class does predict which machines get decided.** All 22 decisions came from four targets: `regular`,
  `exact`, `blocked` and `unknown`. The 127 machines with targets `coin`, `word`, `power`, `walk` or `receding` had
  no decision at all (Fisher's exact test, 22 of 355 against 0 of 127: p about 0.002, before allowing for the
  decisions coming in batches).
- **The odds didn't foresee either halt.** Both new halters (busycoq PRs 144 and 159) were `decode` rows with no
  model. None of the 47 rows that say "probably halts" (routes `neither` and `hunt`) has halted, which fits their
  own small chance of a halt within 100 times the compute.

So the **target** is worth ranking by, and the numeric **P(ever halts)** is not, at least not yet: it has never been
scored. Within the proof routes, rank by target. Use the number only to separate the `coin`/`word` rows, where a
model says the machine halts, from the rest.

## Decisions by target (machines open on 8 December)

| target | open on 8 Dec | proved non-halting | proved halting | decided |
|---|---:|---:|---:|---:|
| `regular` | 59 | 7 | 0 | **12%** |
| `exact` | 57 | 4 | 0 | 7% |
| `unknown` (no model) | 190 | 7 | 2 | 5% |
| `blocked` | 49 | 2 | 0 | 4% |
| `word` | 34 | 0 | 0 | 0 |
| `power` | 32 | 0 | 0 | 0 |
| `coin` | 30 | 0 | 0 | 0 |
| `receding` | 20 | 0 | 0 | 0 |
| `walk` | 11 | 0 | 0 | 0 |
| total | 482 | 20 | 2 | 4.6% |

By route: `proof` 11 of 211, `decode` 9 of 179 (both halts), `model` 2 of 44, `neither` 0 of 39, `hunt` 0 of 8. By
confidence: medium 12 of 157 (7.6%), low 8 of 214 (3.7%), none given 2 of 108, high 0 of 3.

## What this says about the ranking weights

`holdouts/rank.py` adds `ODDS_TARGET_ADJ` to proof-route machines: `regular` +3, `blocked` +3, `receding` +2,
`power` +2, `exact` −3, `walk` −3, `coin` −6.

- `regular` +3 fits the data: it is the best class.
- `exact` −3 fits the data less well. 4 of 57 `exact` rows were decided (busycoq PRs 148 to 151), and 0 of 52
  `power` or `receding` rows were. All four were rows whose "exact coincidence" was already argued to get rarer
  (bounds of 10^-(4.5·10^16) and 10^-(1.4·10^34), or "a bad window gets rarer as timers grow"). This suggests
  `exact` with a vanishing bound is closer to `regular` than to `walk`. But 4 against 0 is weak evidence (Fisher
  p about 0.12), so the weights are left unchanged here.
- `power` +2 and `receding` +2 have no decisions behind them yet.
- `blocked` +3: 2 of 49, both in one PR (PR 158, the inequality transfer), so it counts as one success, not two.

## Caveats

- **Who decided them.** 22 machines in 13 days, all decided outside this repository: 18 by busycoq contributors
  and 4 by DeepMind's cryptids repository. So this measures which machines outside provers found tractable. The
  odds were written to guide our own work, which is a related question but not the same one.
- **Batches.** Several decisions came together (PR 105: four machines; PR 157: three machines; PRs 146 and 147, a
  pair). In effect there are fewer independent events than 22.
- **Time.** 13 days is short. `power` rows may well need longer proofs than `regular` ones. Re-run the script
  after the next batch of decisions; it reads git history, so it needs no snapshot.

## The 22 decided machines

| decided | verdict | machine | row before the decision | by |
|---|---|---|---|---|
| 9 Dec | halts | `1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---` | decode, unknown: no model yet (medium) | busycoq PR 144 |
| 9 Dec | never | `1RB0LA_1RC---_1RD1RA_0RE1LC_1LF0RF_1LD0RC` | proof, regular: small, structural (medium) | busycoq PR 143 |
| 9 Dec | never | `1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---` | decode, unknown: no model yet (medium) | busycoq PR 145 |
| 9 Dec | never | `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD` | proof, regular: small, not quantified (low) | busycoq PR 146 |
| 9 Dec | never | `1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC` | proof, regular: small, not quantified (low) | busycoq PR 147 |
| 9 Dec | never | `1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD` | model, exact: small, not computed (low) | busycoq PR 148 |
| 9 Dec | never | `1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB` | model, exact: small, not computed (low) | busycoq PR 149 |
| 10 Dec | never | `1RB0LB_1LC1RE_1LA1LD_0RB1LF_1LA0RC_---1LC` | proof, exact: about 10^-(4.5·10^16) (low) | busycoq PR 151 |
| 10 Dec | never | `1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RB` | proof, exact: about 10^-(1.4·10^34) (medium) | busycoq PR 150 |
| 12 Dec | never | `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE` | proof, regular: about 0, structural (medium) | DeepMind cryptids PR 105 |
| 12 Dec | never | `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA` | proof, regular: about 0, structural (medium) | DeepMind cryptids PR 105 |
| 12 Dec | never | `1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---` | decode, unknown: no model yet (medium) | busycoq BB6 b9846f0 |
| 12 Dec | never | `1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA` | decode, unknown: no model yet (medium) | busycoq PR 156 |
| 12 Dec | never | `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE` | decode, unknown: no model yet (low) | DeepMind cryptids PR 105 |
| 12 Dec | never | `1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE` | decode, unknown: no model yet (low) | DeepMind cryptids PR 105 |
| 13 Dec | never | `1RB0RD_1LC1RE_1LD0LC_0LE0LC_0RA0RF_1RA---` | decode, unknown: no model yet (medium) | busycoq BB6 38e75fb |
| 17 Dec | never | `1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD` | proof, regular: small, a halt excluded inside a phase (medium) | busycoq PR 157 |
| 17 Dec | never | `1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---` | proof, regular: about 0, structural (medium) | busycoq PR 157 |
| 17 Dec | never | `1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---` | proof, regular: about 0, structural (medium) | busycoq PR 157 |
| 17 Dec | never | `1RB0RA_1LC1RA_0LD1LD_0LE0LC_1LA0LF_---1LC` | proof, blocked: one unit from a halting arm, never on it | busycoq PR 158 |
| 17 Dec | never | `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` | proof, blocked: one unit from a halting arm, never on it | busycoq PR 158 |
| 18 Dec | halts | `1RB0LF_0RC0RB_1LC1LD_1RE0RD_---0RA_1LA0LF` | decode, unknown: no model yet (low) | busycoq PR 159 |

To reproduce: `python3 tools/halting-odds/calibrate.py .` (about 20 s; it reads `git log` for every
`status.json`, so it needs the full history, not a shallow clone).
