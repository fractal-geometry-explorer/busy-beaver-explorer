# Project storage survey, 7 December 2026, 04:55 to 05:00 UTC

Read-only survey by the thread "Make long runs survive server restarts". Total measured: 8.59 GB of the 10 GB limit. Nothing was deleted. Sizes in MB. "Newest" is the date of the newest file inside.

"Landed on main" was verified only where it says so. Everything else is unverified and needs its owner thread or the person to confirm.

| # | Item | MB | Newest | What it is | Landed on main? |
|---|------|----|--------|------------|-----------------|
| 1 | `jobs/` | ~2800 | live | longrun checkpoints of all jobs | see below |
| 2 | `f10-runs/q/` | 923 | 15 Nov | checkpoints of an old run queue | unverified |
| 3 | `countdown-hunt/` | 790 | 22 Nov | `1RB1RF_run/ckpt.pkl` (491), `m3_dfail.pkl` (219) | unverified |
| 4 | `abfast-1RB1LC/coqjobs2/cache/` | 588 | 25 Nov | Nix package cache (`.nar.zst`): a toolchain, not a result | not applicable (re-downloadable) |
| 5 | `repo/handback/` | 324 | 16 Nov | 259 patch folders from 12 to 16 November, including `G11-wip-unverified` with 120 MB of `.txt` | unverified (a bundle named `all-handbacks-applied-2026-11-12.bundle` sits beside it) |
| 6 | `repo/main-snap/` | 166 | 15 Nov | two full git bundles of main at `aeb85dc3` and `76e422aa` | **verified**: both commits are contained in main on GitHub, which is 714 commits ahead |
| 7 | `repo/*.bundle` | 55 | Nov | two more git bundles | unverified |
| 8 | `lead16-0RE1LC/keep/` | 471 | 6 Dec | kept checkpoints of the running accelerator job for 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC | ACTIVE, leave |
| 9 | `halt-hunt/` | 254 | 21 Nov | `regaccel/long2/progress.log` (143) and `progress3.log` (20) are plain logs | unverified |
| 10 | `f01-closedset-sweep/lists/r4.ck` | 247 | 17 Nov | one checkpoint | unverified |
| 11 | `pr60-run/coq-native.nar.xz` | 166 | 21 Nov | Coq toolchain archive, not a result | not applicable (re-creatable) |
| 12 | `rule102-endlayer/` | 141 | 7 Dec | pickles | ACTIVE, leave |
| 13 | `1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF/odometer/visits.jsonl` | 140 | 25 Nov | visit log | unverified |
| 14 | `u-startB/` | 136 | 23 Nov | three 35 MB `.ck` files | unverified |
| 15 | `recent-proofs-followup/` | 125 | 20 Nov | 80 MB log `odometer/logs/m2.log` | unverified |
| 16 | `notes/` | 124 | live | `sweep-backup.bundle` (58, 17 Nov), 47 MB of logs | mixed, notes are live |

Inside `f10-runs/q/`: `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA.ck` (395), its orphan temp file `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA.ck.tmp` (262, a leftover of an interrupted save, junk by construction), `1RB0RA_1RC1RD_1LD1LB_0RF1LE_1LE0LC_---1RA.ck` (263).

Largest finished or stopped folders inside `jobs/`: `1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC----lean-run3` (644, STOPPED), `1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA----lean-run` (613, STOPPED), `1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA-8th-right-end` (428, STOPPED), `holdouts-late-cycler-sweep-big` (263, DONE), `1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_---1LA-kernel-check` (164, DONE). A stopped job's last checkpoint is the only way to resume it.

## Suggested tiers

**Tier 1, about 1.45 GB, no result at risk:** the `.ck.tmp` (262), the two toolchain caches (588 + 166), `repo/main-snap` bundles (166), the `halt-hunt` and `recent-proofs-followup` logs (163 + 80).

**Tier 2, about 2.7 GB, needs confirmation that results landed or are no longer wanted:** `f10-runs/q` checkpoints, `countdown-hunt` pickles, `f01-closedset-sweep/lists/r4.ck`, `repo/handback`, `u-startB`, and the stopped job folders above.

Folders under 100 MB were not examined. All remaining top-level folders together are under 1 GB.
