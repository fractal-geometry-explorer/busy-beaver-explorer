# Heuristic halting odds of the halts-iff machines

`status.json` of every undecided machine whose halting is reduced in Lean (or Rocq) to an explicit map carries a
`halting_odds` field: what a random model of the map says about a halt from the deepest point checked. It is a
heuristic and never a result. `holdouts/rank.py` reads it into `ranking.json` and the table "Halting odds of the
halts-iff machines" in `RANKING.md`.

| key | meaning |
|---|---|
| `log10_p_ever` | log10 of the chance that the run ever halts in the model, from where it has been checked (0: about 1; `null`: no model) |
| `p_ever` | the same in words |
| `p_hunt` | the chance of a halt within about 100 times the compute already spent |
| `outlook` | `halt-found`, `probably-halts-reachable`, `probably-halts-unreachable`, `coin-unreachable`, `unlikely`, `negligible`, `unknown` |
| `route` | `verify` (certify the halt found), `hunt` (a halt hunt pays), `neither` (probably halts, out of reach), `proof` (only a proof can settle it), `model`, `decode` |
| `target` | what a halt needs: `power` (a power of 2 or relative: a residue condition, where a structural invariant is most plausible), `exact` (two growing numbers coincide), `walk` (a drifting counter returns to 0), `coin` (a residue per epoch), `word` (a Markov word reaches a halting word), `unknown` |
| `model`, `proof`, `basis` | the model in one sentence, what it says about a proof, and where the number comes from |

**Halt claims need a confirmation** (checked by `test_halt_claims_confirmed` in `holdouts/test_holdouts.py`). A row whose text says a run reached, found, reported or predicted a halt must call that halt unconfirmed, withdrawn or not reproduced, unless `holdouts/halt_confirmations.json` lists a proof or an exact run for it; a `probably-halts` row rated high (`confidence` high or `p_hunt` starting "high") needs such an entry too; `halt-found` is only for machines decided `halts`. A `halts` decision needs an outside proof compiled here or an entry in that file. An accelerated run that reaches a halt is a prediction until an exact run reaches it.

`odds_data.py` holds one row per machine and `inject.py` writes the rows into the folders (idempotent). A row may
carry a tenth field, the date of an update after `ASOF` (used for the three unary-block machines, updated on
7 December 2026 after their 10^12-application runs in `tools/deep-hunts/unary-blocks`):

```sh
python3 tools/halting-odds/inject.py .
python3 holdouts/rank.py
```

Most numbers are the machine's own heuristic claims evaluated at the deepest point checked (a model of the form
"chance 1/N per round" gives about 1/N at the last N reached); rows marked "new" in `basis` were worked out for this
table.

## Near-miss rows (7 December 2026)

`odds_nearmiss.py` holds 44 more rows, for machines whose halting is DeepMind's segmented step map (their Lean
proofs give halts iff the map reaches `none`). They come from near-miss logs (`tools/deepmind/stepmap-nearmiss`) and
use two more targets: `blocked` (a halting arm's neighbours occur all the time and the arm never) and `receding`
(approaches die out). `log10_p_ever` is `null` for them. `inject.py` writes both files' rows; a machine in
`odds_data.py` keeps that row.

**Calibration.** `calibrate.py` scores every decided machine against the last `halting_odds` row it had while open
(read from git history) and tallies the 8 December snapshot by target, route and confidence. It writes
`holdouts/odds_calibration.json`; the write-up is [holdouts/ODDS_CALIBRATION.md](../../holdouts/ODDS_CALIBRATION.md).

    python3 tools/halting-odds/calibrate.py .

## What a week of hunting is worth (23 December 2026)

`hunt_value.py` turns the rows of the board's 56 orbit entries into the chance of a halt within one CPU-week and a
median wait, from the depth reached and the measured speed of each machine's fastest engine, and writes
[`holdouts/HUNT_VALUE.md`](../../holdouts/HUNT_VALUE.md) and `holdouts/hunt_value.json`. The depths, speeds and rates
of the hunts with a real chance are hand-set in its `HUNT` table: update a row there when a hunt goes deeper, then

```sh
python3 tools/halting-odds/hunt_value.py
```
