# State-C run of DeepMind's table (thread "Decide 1RB0LD_1LC1RE from its state-C table")

Goal: Lean proof that 1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RF---_0LD1RA started in state C never halts
(TNF 1RB0LD_1RC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB), which with SyncDM.lean decides the holdout.

- eng/parse.py, eng/engine.py: Python port of the executable part of DeepMind's certificate engine
  (cryptids BusyBeaver/BB6/NonHalt/M_1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RFHHH_0LD1RA.lean). `python3 engine.py`
  replays all 46 of their chunks exactly and checks their glider.
- eng/driver.py, eng/driver2.py: a driver that finds commands (macro / scan / side-call batch `.b`) by itself;
  driver2 does a BFS to the next configuration where a `.b` applies.
- eng/runner.py: runs it with checkpoints; eng/gen_lean.py writes the Lean file in their framework.
- Needs the cryptids clone at /tmp/cryptids (git clone https://github.com/google-deepmind/cryptids).

## Status, 6 Dec 2026 (afternoon UTC)

- The state-A run (sanity check) reached DeepMind's glider after 55,088 driver commands; the generated Lean file
  (TestOursA) compiled with exit 0 in 3m43s in the cryptids build.
- The state-C run is the longrun job `1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB-statec-driver`
  (checkpoint = ckpt.json + cmds.jsonl; `--verify` replays the last batch). It runs `BFSN=120 python3 lr_runner.py C 500`.
  BFSN=120 (BFS node cap) gives about 9x the progress of 600.
- By 14:45 UTC: 403,500 commands, tape about 10^101 cells, 300-550 runs, no glider and no halt.
  DeepMind's own A-start run reached its glider at about 10^27 cells. Nothing is known that says the C start ever reaches one.
- The first 6,000 C commands, generated with `gen_lean.py cmds.jsonl out.lean 6000 C`, compile in Lean (36 s).
- When the run ends in a glider: `gen_lean.py cmds.jsonl M_1RB0LD_1RC1RE_1LA1RC_1RA0LC_0RFHHH_0LD1RB.lean 0 C`
  splices final_c.lean.tpl (theorem `is_not_halt_C : IsNotHalt targetC`), then compile it in the cryptids clone.
- Paused 16:27 UTC 6 Dec at 458,047 commands, tape about 8*10^110 cells, still no glider or halt.
  Resume with `longrun.py retry <job>` then `longrun.py run <job> --who ...`.
