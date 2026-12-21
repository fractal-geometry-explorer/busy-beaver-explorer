# 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA--- : cursor budget lemma (8 Dec 2026, item 11 of brainstorm-20-dec08)

Result: the even-gap lemma is FALSE. The run from blank tape makes an odd arrival at a stalled | 1 "110" and
holds 1111 at round 134,330, step 20,328,981,448 (plain C sim sim.c agrees cell for cell). The 1110 walks on.
Repo: py/oddarrival.py, lean/OddArrival.lean (merge-train patch 37843-odd-arrival).

Files:
- sim3.py: Sim3 (tok.py with the `| 1` tail kept as a count, pure-round jumps) and Sim4 (+ jumps over cursors crawling
  through the tail, each checked on one explicit period). Sim4 agrees with sim.c at step 124,921,351,624 (cell for cell).
- long4.py / long4.txt: the run to round 3,156,038 (1.77e13 steps): 1111 only at round 134,330; words before a
  separator only "1", "0", "11"; cursor-free (PURE) tapes at rounds 1, 60, 549, 827, 134436, 1056282, 2020073.
  It slows down past 1.7e13 (main token list ~280k: Python rounds over the whole tape).
- syn.py: arrivals at a stalled 1110 (now `oddarrival.py stalls` in the repo).
- sim.c: plain C simulator, prints the tape at step N.

Next if anyone continues: a C++ port of Sim4 to go past 1e14; or work on the new target (no "110" before a separator /
no stalled 1110 before a separator), which needs collisions "0" 2 "10" | or a double separator | |.
