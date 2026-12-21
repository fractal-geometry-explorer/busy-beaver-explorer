# Base-4 wall counter 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC--- : merger table (brainstorm-20-dec08 item 14)

Result (8 Dec 2026): patch `merge-train/incoming/wc4-merger-table.patch` (README section "Merger table and drift",
py/merger_table.py, data/merger_table_halts.txt, lean/Drift.lean, status.json claims, recent.d entry).

- 15,960 merger cases: 551 HALT, all through U = 11000 (S1 run 0 merging after S1, K=1). Born at once: halts only if
  the right neighbour's run r <= 2; depends on the next digit, never on anything left. Others = two close mergers.
- Halt path: U -> V(1110) or W25 -> W33/W41 -> W22 (1100) -> F reads 1.
- Drift Delta = life(z) - 4 life(x) + phase(z), life(p,r)=4(r+[p>=2])+2-p, conserved (Lean, kernel); =4r+2 at x's merge.
  Halting needs K(y,x)=1 and Delta(x,z) in {2,6,10}.
- 2.88e90 state: 19/74 triples K=1, 5 with Delta>0, min 995,918,171,871,079,394.
- Random tapes (rnd.c): 9/400 halt with every run >= 8.
- Next: Delta at births and mergers (several Delta values sit near powers of 2) -> odds or proof; extend table with a
  third small-run digit on the right.
Files here: rnd.c, trace.py, ubirth.py (U-fate table ubirth.out), mtab.py (+mtab_final.out, merger_table_full.txt), drift.py, dcheck.py.
