# Baselines on the benchmark

One line per tool run on `decided.json` (127 machines). "Closed" counts correct verdicts; any wrong verdict is
listed. Add a line whenever a new tool is tried, even when it closes nothing: that is the point of this file.

| Date | Tool and settings | Closed (by class) | Wrong | Notes |
|---|---|---|---|---|
| 2026-12-04 | `tools/c/ngramcps.c`, width 4 both sides, plain, `-m 2000000`, 30 s | 0 / 127 | 0 | expected: every holdout was already rejected by bbchallenge's n-gram CPS |
| 2026-12-04 | `tools/c/rleaccel.cpp`, `auto`, 25 s per machine | 0 / 127 | 0 | no halt reached and no proved cycle; the H1 halts lie far past 25 s of macro steps (many past 10^75 steps, rleaccel's overflow limit) |
| 2026-12-04 | remainder shields (`modrle`, `modrle2`, `modrle3`; see `/mnt/project-files/remainder-shields/RESULTS.md`), run before this benchmark existed | 0 of the 16 hard non-halters and 0 of the 23 halters among the 39 stack-reduced machines | 0 | the soundness check there used the 39 only |
| 2026-12-04 | token FAR (`tokfar`; see `notes/tokfar-20261204.md`), run before this benchmark existed | 0 of the 69 then-decided non-halting holdouts | 0 | PR 112's proof needs CPS contracts on top of its token DFA |
| 2026-12-04 | `tools/wfar/bench.sh` (weighted closed tape languages, automata up to 2+3 states), 200 s; full configurations (3+3, 2+4, 4+2) on the 74 non-halters of N1/N2/N4/N5 as longrun jobs | 0 / 127 (full: 0 / 74) | 0 | closes random non-halters that plain 4+4-state automata cannot; see `notes/wfar-20261204.md` |
| 2026-12-04 | `tools/c/fuzzscreen.c` random structured tapes (screen, gives no verdict), W 500 then 650, 50 then 200 trials | 0 / 127 (not a decider) | 0 | confirmed signals on 19 of 76 non-halting vs 5 of 51 halting; residue lattice on 0 non-halting and 2 halting (H1); `holdouts/recent-proofs/followup/fuzzscreen.md` |
