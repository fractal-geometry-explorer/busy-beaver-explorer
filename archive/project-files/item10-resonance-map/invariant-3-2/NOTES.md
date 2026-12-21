# Invariant for the 3/2 refreeze map (thread "Find an invariant for the 3/2 refreeze map", 9 Dec 2026)

Result: no invariant found; a Lean proof that none of the simple kinds can exist, and measurements behind a rough odds model.
Full write-up: holdouts/1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE/README.md, "Why the 3/2 map is Collatz-hard"
(patch merge-train/incoming/runner-wall-family.patch).

- lean/Family.lean (kernel): for all k, b with 3k = 2b, `4 D^k 1 D^(b+2) 1 D 2 D^(2k+2) 2 0 | 1 R` halts.
  k = 2m: 1090m^2 + 2192m + 1103 steps (computed m = 0..40).
- Resonant rows = 2/3 progressions of walls toward the stopping point (continuum version of the plain-row formula).
- arr.c / arrd.c (repo: py/arrivals.c): contact offsets d for all three runs to 1e11 -> arrivals_3runs_1e11.txt.gz
  (columns: type cycle d step runnerCell firstWallCell; type 1 = "2 0", 2 = "2 2 0", 3 = "2 1 0", 9 = plain merge).
- ens.c (repo: py/ensemble.c) on stage2_dumps.tgz (the 22 frozen-2-0 tapes; s1_5_83 is a tape-end artefact):
  17 of 21 never get a runner to the 2 0; 4 give 5.3%, 16.1%, 1.3%, 3.5% stage 3; 0 of 522 stage-3 samples reach 0 0.
- ss.c (repo: stage_scan.c RND mode), scale.sh: random rows, stage rates by gap scale (scale_K4.txt, scale2_K4.txt).
- gpsearch.py: rows on a 2/3 progression at larger scale reach 0 0 but never halt (gp8_7.txt).
- show.py / watch.c / turn.py: tracing helpers.
