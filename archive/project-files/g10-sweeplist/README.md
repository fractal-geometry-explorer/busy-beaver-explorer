# G10 and busycoq PR 144 (thread "Apply #144's accelerator to G10 machines", 10 Dec 2026)

- screen-20261210.txt: sweeplist on the 37 open G10 holdouts whose runs stopped below 10^25 steps, K = 2, 2b, 3, 3b, 4b, 25 s each. No halts.
- Code and write-up are in the merge-train patch incoming/sweeplist-pr144.patch:
  tools/py/bbtools/sweeplist.py, holdouts/recent-proofs/followup/sweeplist-pr144.md,
  holdouts/1RB0LA_0LC0RD_0RE1LA_0RC1LB_1LE0LF_1RD---/extract144/ (PR 144's stepper extracted to OCaml).

## 2026-12-10 evening: sweeplist2 (not queued)
- sweeplist2-wip.patch: ragged periodic list nodes with lazy per-column drift (#144's Pref idea), pop/push at both ends, joins.
  Checked against plain simulation (tapesteps.c) at K=2, 2b, 3: 0 mismatches. Reaches 3e10 steps on the #144 machine in 40 s (sweeplist: 1.3e10).
- Round jumps (RoundMixin) never fire on the #144 machine: each sweep also advances the base-3 counter
  on the right (10^a 01^b 00 ... digit runs), so no two rounds have the same shape. Would need #144's carry/localAdd counter abstraction.
- screen2-20261210.txt: all 37 G10 holdouts at K=2/2b/3/3b, 25 s each. No halts, none past its old limit.
  sweeplist2 is mostly slower than sweeplist there (no round jumps); only gain 1RB0RD_1LC0RA_1LA0LB_1RE0LC_1RA1RF_0RB--- 10^9.3 -> 10^11.3 (limit 10^16).
