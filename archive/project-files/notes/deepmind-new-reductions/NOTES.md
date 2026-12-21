# Scratch for "Learn from DeepMind's segmented reductions" (6 Dec 2026)

- sig.json, clusters.json, pairs_j.json, dyncmp.json, simres_100000.json: raw outputs behind holdouts/DEEPMIND_NEW_REDUCTIONS.md.
- OrbitIff.lean: generic lemma `isHalt_iff_orbit_none` (sound macro step + start reached => IsHalt M <-> orbit reaches none),
  written against DeepMind's BusyBeaver.Basic. NOT compiled yet (Mathlib build was stopped once the same-map pairs
  turned out to start differently). Meant for lead 1 (segmented F03 pair) once an explicit successor function exists.
- assemble_seg.py: F03-style assembler for two segmented proof files sharing stepMacro/s0 (A whole, B's differing
  declarations renamed _B, adds stepMacro_none_halts from segmented_system_closed). Only useful when the starts agree.
- Checked: the 3 same-map same-table pairs (F01, F10, F11) start in different states; for the two with a computable map,
  neither orbit reaches the other start in 1e6 macro steps and the first 3,000 states share nothing.

## 7 Dec 2026 (leads reopened)
- Lead 1: already done on main (merge train 18, tools/deepmind/segmented/pair-1RB1LA). Second proof by splitting F0
  queued as merge-train/incoming/1rb1la-pair-split-proof.patch. Lean workspace: /home/user/ext/cryptids/BusyBeaver/Lead1
  (lost with the machine; regenerate with split/make_asharp.py).
- Twins: swap_table.py reruns a DeepMind proof with a twin's table. Failing lemmas listed in split/README.md. For
  1RB0LC_0RC0RF_..._1RE--- / 1RB0LC_0RC1RF_..._1LD---, the failing cases (mD, L, 1::1::R) never occur in 300k
  macro steps (Python port of stepMacro in /tmp/orb.py, not kept).
- Lead 2 triage: of the open segmented machines with both halves restricted, 70 carry ℕ parameters (zero-run lengths;
  token DFA = cell DFA in unary, where satctl is already negative to 11 states), 24 have finite token types, but none
  of those 24 has a computable stepMacro and most are binary counters closed by arithmetic invariants
  (e.g. rem w ≥ 2^|z|), which no DFA expresses. 11 not classified. So a blanket token-DFA search looks unpromising;
  targeted orbit invariants (like excluding the twin cases above) are the better use.
