# Halt-preimage modular screen (leads-50-20261206 item 31), 6 Dec 2026

Raw results of tools/hpre/grid.py (grid.jsonl, 3,170 runs on 37 maps), empres.py (empres.jsonl, 3,000-step orbits;
empres_long.jsonl, 300,000-step orbits of the DeepMind micro-step maps). Summary and write-up: tools/hpre/README.md
section 6 and tools/hpre/modscreen.json (patch merge-train/incoming/halt-preimage-modular-screen.patch).
Result: no residue invariant on any map; meet depth with the halting preimage grows with the modulus.
Follow-ups checked by hand: 1RB0LC_0LC0RF (T4 m16) meets at k=16 with 30k steps; 1RB1RE_1LC0RA_1RD0LB (m64) k=4 with 30k;
1RB1LD_1RC0RA (m64) k=100 with 100k steps.
