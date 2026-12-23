# Technique matching

Which open holdouts behave like machines that were decided recently, and by which proof? Write-up and reading of
the result: [`holdouts/recent-proofs/technique-matching-dec23.md`](../../holdouts/recent-proofs/technique-matching-dec23.md).

| file | what it is |
|---|---|
| `feat.c` | runs one machine from the blank tape and prints raw statistics at 10^6, 10^7 and 10^8 steps as one JSON line |
| `features.py` | turns those lines into `features.tsv` (14 table and 53 behaviour features per machine, unchanged by mirroring and renaming) and `grams.tsv` (12-cell windows of the tape at 10^8 steps) |
| `technique_names.json` | readable names for the proofs of the machines decided since 1 December 2026 |
| `match.py` | distances, the three validation checks, and the ranking. Reads `holdouts/progress.json`, `external.json`, `related.json`. Needs numpy only |
| `validation.txt` | output of `match.py --lang`: checks, calibration, and the five nearest open machines for each proof |
| `ranking.tsv` | the 466 open machines by distance to the nearest machine decided since 1 December, with its two nearest |
| `near_tables.tsv` | open machines whose table is within three transitions of such a machine |

```
gcc -O2 -o feat feat.c -lm
python3 -c "import json; [print(t['machine']) for t in json.load(open('../../holdouts/triage.json'))]" | xargs -P4 -n1 ./feat > feats.jsonl
python3 features.py feats.jsonl features.tsv grams.tsv
python3 match.py --lang [--since 2026-12-01]
```

To refresh after new decisions: regenerate `holdouts/progress.json`, add names for the new proofs to
`technique_names.json`, and run `match.py` again. The features do not change. A distance below 0.61 is worth a look;
above 0.70 it means nothing (see the calibration in `validation.txt`).

Trust level: heuristic. Nothing here proves anything about any machine.
