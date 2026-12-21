# DeepMind's run-length engine, ported to Python (exploratory)

Source: google-deepmind/cryptids 3647718, BusyBeaver/BB6/NonHalt/M_1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RFHHH_0LD1RA.lean.
All credit for the engine, macro rules, scans and counter lemmas goes to DeepMind.

- leanparse.py: reads words, 118 macros, 15 scans, 47 configs, 46 chunks from the Lean file.
- engine.py: Runs ops, qk, apply_macro, use_scan, qC_many (counter) and the glider test qJ, ported line by line.
- replay.py: replays the 46 chunks; all 46 reproduce cfg_1..cfg_46 and qJ(cfg_46) is true.
- vmac.py: checks every macro against direct simulation (all 118 hold).
- planner.py / drive.py: a search that picks the next command itself (counter with maximal calls over all digit parses, scans with maximal n, else one machine step).
  `python3 drive.py 0 N` (start A) reaches DeepMind's glider after 644,449 commands.
  `python3 drive.py 2 N [snapshot.pkl]` runs from start C (the reduction target of holdout 1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB).

Start C result (18 November 2026): no glider and no halt after about 10 million commands; tape counts above 10^95 and still growing.
