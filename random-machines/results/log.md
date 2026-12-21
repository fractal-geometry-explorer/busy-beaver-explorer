<!-- claude-science-folder-record: Claude Science rewrites this file after each cell until you edit it; keep your own notes in another file -->
# Claude Science log

What Claude ran in this folder and what those runs asked of Claude Science, oldest first, written by Claude Science from its records. `notebook.ipynb` beside this file holds the cells themselves with their outputs; the cell numbers here are the notebook's.
Environment prj-p-eegtnqjhrjh6-py: not built: Claude saw no package request succeed in this conversation; Python cells ran on the compute service's own Python.
Not recorded: which of your files a cell opened, and the conversation itself.
Not listed: a cell that was refused outright, such as one in a language that this machine does not have.
Opening `notebook.ipynb` in JupyterLab, or following a link or path in it or in this file, can run code that a cell wrote, as you; a copy in an empty folder that cells do not write, with JupyterLab started there, lowers that risk and does not end it.

## Conversation 1 · 2026-12-19

```text
02:16  cell 1 · Python · 0.1 s — Check compute environment and compiler
02:21  cell 2 · Python · 6.8 s — Split random-walk trap bound into bulk and edge parts
       (the kernel had been replaced before this cell: earlier variables were gone)
       wrote results/srw_bulk_edge_split.csv
02:22  cell 3 · Python · 0.1 s — Compute exact random-walk bulk limit by dynamic programming
02:22  cell 4 · Python · 0.0 s — Fit decay of the edge part
02:23  cell 5 · Python · 1.5 s — Measure backward range dwell times on machine paths
       wrote results/machine_backward_dwell.csv
02:23  cell 6 · Python · 0.0 s — Summarize dwell times and bulk/edge values for the figure
02:24  cell 7 · Python · 0.6 s — Draw random-walk lemma figure
       wrote results/random_walk_lemma.png
02:24  cell 8 · Python · 0.3 s — Redraw figure with labels off the data
       wrote results/random_walk_lemma.png
03:01  cell 9 · Python · 26 s — Extend edge-part simulation to longer walks
       (the kernel had been replaced before this cell: earlier variables were gone)
       wrote results/srw_bulk_edge_split.csv
03:03  cell 10 · Python · 16 s — Measure inward bias of fresh vs copied moves
       wrote results/inward_bias.csv
03:03  cell 11 · Python · 25 s — Fit edge decay; inward bias during exploration only
       wrote results/inward_bias.csv
03:04  cell 12 · Python · 0.7 s — Redraw lemma figure with longer walks
       wrote results/random_walk_lemma.png
03:08  cell 13 · Python · 1 min 8 s — More random walks to pin the edge decay rate
       wrote results/srw_edge_precision.csv
03:08  cell 14 · Python · 1.4 s — Measure copied-move runs by direction during exploration
       wrote results/copied_runs_summary.csv
03:09  cell 15 · Python · 4.9 s — Bulk sum under worst-case confining copied moves
       wrote results/adversarial_confinement.csv
03:10  cell 16 · Python · 3.0 s — Worst-case confinement with copied runs of mean length 4.6
       wrote results/adversarial_confinement_runs.csv
03:16  cell 17 · Python · 0.7 s — Evaluate the worst-case confinement bound constant
       (the kernel had been replaced before this cell: earlier variables were gone)
       wrote results/worst_case_bulk_bound.csv
03:16  cell 18 · Python · 0.0 s — Recompute worst-case bound constant in log space
       wrote results/worst_case_bulk_bound.csv
03:33  cell 19 · Python · 0.3 s — Edge scaling check and copied-run length tail
       (the kernel had been replaced before this cell: earlier variables were gone)
       wrote results/copied_run_tail.csv, results/edge_scaling.csv
03:34  cell 20 · Python · 0.1 s — Share of traps not explained by single-path replays, by stage
       wrote results/branching_share.csv
03:34  cell 21 · Python · 3.5 s — More N=100,000 checkpoints for the branching share
       wrote results/branching_share.csv
03:34  cell 22 · Python · 8.5 s — Trap census using best window over all visits
       wrote results/branching_share_any_visit.csv
04:46  cell 23 · Python · 12 s — Spliced-trap census at larger N
       wrote results/branching_share_any_visit.csv
04:47  cell 24 · Python · 0.2 s — Pool spliced-trap counts over large N
       (the kernel had been replaced before this cell: earlier variables were gone)
       wrote results/spliced_pooled.csv
04:48  cell 25 · Python · failed after 0.2 s — Exact trap bound split into spliced and single-path parts
       AssertionError: 
04:48  cell 26 · Python · 33 s — Exact trap bound split into spliced and single-path parts
       wrote results/exact_bound_spliced_part.csv
09:41  cell 27 · Python · 11 s — Verify the edge-part decomposition on random walks
       wrote results/edge_decomposition_check.csv
09:42  cell 28 · Python · 11 s — Recheck edge decomposition with corrected bound
       wrote results/edge_decomposition_check.csv
09:53  cell 29 · Python · 8.4 s — Term A under outward adversary and on machine paths
       wrote results/edge_outward_adversary.csv, results/edge_terms_machine_vs_rw.csv
10:07  cell 30 · Python · 2.3 s — Diffusion check and copied-run replay check on machine paths
       wrote results/copied_runs_vs_replayed.csv, results/machine_msd.csv
10:08  cell 31 · Python · 2.3 s — Rerun with math header for a correct correlation
10:35  cell 32 · Python · 6.3 s — Check concentration of the reachable state share
       wrote results/reachable_concentration.csv
10:36  cell 33 · Python · 21 s — Exact Cauchy-Schwarz bound for edge term A on random walks
       (the kernel had been replaced before this cell: earlier variables were gone)
       wrote results/termA_explicit_bound.csv
10:37  cell 34 · Python · 53 s — Check precision and asymptote of the term A bound
10:38  cell 35 · bash · 1 h 37 min — More 10-million-state halt-free runs (seeds 2001-2120)
10:38  cell 36 · Python · 0.2 s — Uniform constants for the term A bound
       wrote results/termA_factor_scaling.csv
10:40  cell 37 · Python · 12 s — Term A factors on machine paths versus random walk
       wrote results/termA_factors_machine.csv
10:40  cell 38 · Python · 10 s — Test past/future independence of term A factors on machine paths
       wrote results/termA_past_future_independence.csv
10:41  cell 39 · Python · failed after 0.0 s — Halting share in three models from halt-free table use
       SyntaxError: '(' was never closed (<run>, line 14)
10:41  cell 40 · Python · 0.2 s — Halting share in three models from halt-free table use
       wrote results/halting_share_from_coupling.csv
10:42  cell 41 · bash · failed after 1 h 57 min — 100-million-state halt-free runs
       ServiceStopped: the compute service stopped running while the run was in its care; its output up to the last time the…
10:42  cell 42 · Python · 0.4 s — Distribution of table share used, by N
       wrote results/table_use_tail_by_N.csv
10:43  cell 43 · Python · 18 s — Future factor conditional on distance to the tape edge
       wrote results/termA_future_given_edge_distance.csv
10:44  cell 44 · Python · 0.3 s — Trap hazard as a function of table share used, by N
       wrote results/trap_hazard_by_x_and_N.csv
10:45  cell 45 · Python · 0.4 s — Integrate the late-regime trap hazard
10:45  cell 46 · Python · 0.4 s — Limiting halting probability in three models from late hazard
       wrote results/limit_estimate_from_late_hazard.csv
19:59  cell 47 · Python · 0.4 s — Halting share by N including new 1e7 and 1e8 runs
       wrote results/halting_share_from_coupling.csv
19:59  cell 48 · bash · 43 min — Trap hazard below x = 0.35 at N = 1e6 and 1e7
20:00  cell 49 · bash · 4 h 41 min — More 100-million-state halt-free runs (seeds 18-60)
20:09  cell 50 · Python · 0.4 s — Low-x trap hazard with the new 1e6 batch
       wrote results/trap_hazard_low_x.csv
20:44  cell 51 · Python · 0.4 s — Low-x trap hazard with the 1e7 stopped batch
       wrote results/trap_hazard_low_x.csv
20:44  cell 52 · Python · 1.1 s — Figure: halting share and trap hazard vs N
       wrote results/halting_trend_and_trap_hazard.png
20:45  cell 53 · Python · 0.0 s — Inspect saved copied-run arrays
20:45  cell 54 · Python · 1 min 7 s — Tail of copied-run lengths with many more runs
       wrote results/copied_run_tail_large.csv
20:50  cell 55 · Python · 49 s — Anatomy of long copied runs: distinct transitions and cells per step
       wrote results/copied_run_anatomy.csv
20:59  cell 56 · bash · 1 h 24 min — 3,000 more full runs at N = 1e6
22:24  cell 57 · Python · 0.3 s — Updated halting share and late-regime hazard
       wrote results/halting_share_from_coupling.csv, results/trap_hazard_high_x.csv
22:24  cell 58 · Python · 0.2 s — Redo the limit estimate with 3,640 machines at 1e6
       wrote results/limit_estimate_from_late_hazard.csv
22:25  cell 59 · Python · 1.1 s — Redraw the trend figure with the new 1e6 and 1e8 data
       wrote results/halting_trend_and_trap_hazard.png
22:25  cell 60 · bash · failed after 9 h 26 min — Second stream of 100-million-state runs (seeds 101-160)
       ServiceStopped: the compute service stopped running while the run was in its care; nothing that it printed is kept
— 2026-12-20 —
00:53  cell 61 · Python · 0.0 s — Halting share at N = 1e8 with all runs so far
00:54  cell 62 · Python · 0.1 s — Remaining 1e8 table columns
01:54  cell 63 · bash · failed after 5 h 56 min — More 100-million-state runs (seeds 61-100)
       ServiceStopped: the compute service stopped running while the run was in its care; nothing that it printed is kept
03:38  cell 64 · Python · 0.1 s — Latest halting share at N = 1e8
03:45  cell 65 · Python · 0.6 s — Build and smoke-test the clone test of the conditional local bound
03:45  cell 66 · Python · 12 s — Clone test across many fixed pasts, including pasts at the tape edge
       wrote results/clone_test_conditional_local_bound.csv
03:46  cell 67 · Python · 33 s — Which pasts break the conditional local bound
       wrote results/clone_test_conditional_local_bound.csv
04:18  cell 68 · Python · 1 min 23 s — Clone test at N = 1e4, 1e5, 1e6: is the worst-past constant N-independent?
       wrote results/clone_test_by_N.csv
04:22  cell 69 · Python · 0.4 s — Clone test restricted to pasts still exploring
       wrote results/clone_test_by_N_summary.csv
04:40  cell 70 · Python · 51 s — Per-past drift and near-maximum time on machine paths
       wrote results/clone_test_drift_nearmax.csv
04:44  cell 71 · Python · 12 s — Chance of a new maximum soon, from pasts at the tape edge
       wrote results/clone_test_new_max.csv
04:45  cell 72 · Python · 0.4 s — How common are edge pasts with no quick new maximum
05:44  cell 73 · Python · 0.1 s — Halting share at N = 1e8, 90 machines
05:45  cell 74 · Python · 2 min 5 s — Copied-run length given the past, across many pasts
       wrote results/clone_test_run_length.csv
06:49  cell 75 · Python · 0.4 s — Is conditional drift outward at the tape edge?
06:50  cell 76 · Python · 2 min 18 s — Test the elephant-walk model of the drift: drift vs history slope
       wrote results/clone_test_elephant_drift.csv
06:53  cell 77 · Python · 0.5 s — Check spread from the origin against the elephant-walk prediction
07:03  cell 78 · Python · 55 s — Elephant-walk memory strength at fixed table share across N
       wrote results/elephant_memory_by_N.csv, results/elephant_memory_by_N_summary.csv
07:16  cell 79 · Python · 21 s — Term A factors for elephant random walks with weak memory
       wrote results/elephant_walk_termA_factors.csv
08:51  cell 80 · bash · still running when this was written — Resume 100-million-state runs, stream 1 (seeds 66-100)
08:51  cell 81 · bash · 10 h 40 min — Resume 100-million-state runs, stream 2 (seeds 128-160)
10:51  cell 82 · Python · 0.3 s — Halting share at N = 1e8, 96 machines
12:40  cell 83 · Python · 0.1 s — Halting share at N = 1e8, 101 machines
12:41  cell 84 · Python · 2.9 s — Redraw the trend figure with 101 machines at 1e8
       wrote results/halting_share_from_coupling.csv, results/halting_trend_and_trap_hazard.png
15:11  cell 85 · Python · 0.1 s — Halting share at N = 1e8, 118 machines
18:31  cell 86 · Python · 0.2 s — Halting share at N = 1e8, 132 machines
18:31  cell 87 · bash · cancelled after 41 s — Queue 100-million-state seeds 161-200 for after stream 2
19:22  cell 88 · bash · still running when this was written — Run 1e8 seeds 161-200 once stream 2 finishes seed 160
20:11  cell 89 · Python · 0.1 s — Latest halting share at N = 1e8
```

<!--
These last lines are Claude Science's own, so that Vim and Neovim
take no words of this log for their settings.
-->
