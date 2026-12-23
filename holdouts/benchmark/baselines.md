# Baselines on the benchmark

One line per tool run on `decided.json` (127 machines). "Closed" counts correct verdicts; any wrong verdict is
listed. Add a line whenever a new tool is tried, even when it closes nothing: that is the point of this file.

| Date | Tool and settings | Closed (by class) | Wrong | Notes |
|---|---|---|---|---|
| 2026-12-04 | `tools/c/ngramcps.c`, width 4 both sides, plain, `-m 2000000`, 30 s | 0 / 127 | 0 | expected: every holdout was already rejected by bbchallenge's n-gram CPS |
| 2026-12-04 | `tools/c/rleaccel.cpp`, `auto`, 25 s per machine | 0 / 127 | 0 | no halt reached and no proved cycle; the H1 halts lie far past 25 s of macro steps (many past 10^75 steps, rleaccel's overflow limit) |
| 2026-12-04 | remainder shields (`modrle`, `modrle2`, `modrle3`; see `/mnt/project-files/remainder-shields/RESULTS.md`), run before this benchmark existed | 0 of the 16 hard non-halters and 0 of the 23 halters among the 39 stack-reduced machines | 0 | the soundness check there used the 39 only |
| 2026-12-04 | token FAR (`tokfar`; see `notes/tokfar-20261204.md`), run before this benchmark existed | 0 of the 69 then-decided non-halting holdouts | 0 | PR 112's proof needs CPS contracts on top of its token DFA |
| 2026-12-04 | `tools/c/fuzzscreen.c` random structured tapes (screen, gives no verdict), W 500 then 650, 50 then 200 trials | 0 / 127 (not a decider) | 0 | confirmed signals on 19 of 76 non-halting vs 5 of 51 halting; residue lattice on 0 non-halting and 2 halting (H1); `holdouts/recent-proofs/followup/fuzzscreen.md` |
| 2026-12-04 | `tools/c/rleaccel.cpp --tc` (record test for translated cyclers), `auto`, 45 s per machine | 0 / 127 | 0 | the N1 translated cyclers start past what 45 s reaches; run alone at `6b` for about 5 minutes it does close `1RB0LA_1LC0RD_0LD1LA_1LF0RE_1LB1RE_1RD---` (N1, PR 63): cycle found at 1.25·10^15 steps, macro 76,995 → 160,958,928 |
| 2026-12-04 | `tools/py/bbtools/tcrec.py MACHINE multi 50` (same test on `rleaccel_rec`, 10 settings × 5 s) | 0 / 127 | 0 | too little time per setting for any N1 machine |
| 2026-12-23 | `tools/far/macfar.cpp` and `macrepwl.cpp` via `macsweep.py` (FAR and RepWL over the words of a `ruledraft` vocabulary picked from 10^8 steps; blank start), 8 s per run | 0 / 158 (0 of 102 non-halters) | 0 | also 0 of the 155 open machines of the decode pass, blank and warm start; `/mnt/project-files/notes/macro-deciders-20261223.md` |
