# Leads 7 Dec item 19: recursive near-miss grammar (1RB0RF_1LC0RA_1LD1LB trio)

Result (patch merge-train/incoming/trio-one-trajectory.patch, branch claude/project-thread-8n33zp, commit 9b668e36-amended):
- Every block of zeros lives the beginning of one fixed run T (fresh head block (1,0) on endless zeros).
- Halting sizes: s = c+2 for each restart (z_restart) or spawn (spawn_zp) point c of T: 2, 28, 74, 114, 288, 622, 715, 772,
  1044, 1209, 3391, ... Direct runs (c/gapdirect.c) confirm exactly these for s <= 4000.
- py/tgram.py: exact jump; far runs 3,641 / 3,661 / 3,710 cycles (A/C/E), ~10^4200 steps, no halting size. runs/ here has
  the full JSON and logs.
- Not a substitution: factor complexity of T's event word p(n)/n^2 = 2.7, 4.0, 9.4 (n = 8, 16, 32); restart ratios do not repeat.
- Heuristic odds beyond the runs < 10^-1000. Board entry moved to the orbit tier.
Next (not done): a proof would have to compare the sizes made (ternary exit map) with T's points; a Lean frame lemma for
"a block's life is a prefix of T" on the Move relation of lean/Blocks.lean would make the jump a theorem.
