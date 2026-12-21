# Storage cleanup, 14 December 2026 (approved by the project owner)

Storage went from 9.4 GB to 5.44 GB of the 10 GB limit.

- Deleted 1,617 regenerable build outputs (.vo/.glob/.olean/__pycache__ etc.), 19 MB.
- longrun: for 283 DONE/STOPPED jobs, deleted every gen/ folder except the newest whose MANIFEST sizes match (or the one DONE.json names). 1.56 GB. Skipped: 1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD-halt-hunt-2 (no generation verified).
- gzip'd in place (now `<name>.gz`, checked by sha256 against the original before the original was removed). Read them with `gzip -dc` or Python `gzip.open`:
  - f10-runs/q/1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA.ck
  - f10-runs/q/1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA.ck
  - f01-closedset-sweep/lists/r4.ck
  - countdown-hunt/m3_dfail.pkl
  - 1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF/odometer/visits.jsonl
  - repo/handback/G11-wip-unverified/rv.txt
  - recent-proofs-followup/odometer/logs/m2.log
  - f07-wip/long_67879.jsonl
- Left alone (they barely compress): countdown-hunt/1RB1RF_run/ckpt.pkl (515 MB), two ~60 MB .pkl state files, two git bundles.
