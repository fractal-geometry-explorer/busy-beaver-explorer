# Difftest batch 3 (leads-50-20261206 item 33), thread "Difftest the remaining Lean maps"

Work clone: /home/user/bbe (local, branch batch3). Scripts go to crosscheck/lean-ports/.
Out of scope (engine, not a map port): regcheck.py (region memo), deep.py, triage/rleaccel/tmrun, f05 family (batch 1).

Candidates (machine: Lean map -> port behind the deep claim):
- [x] 1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---: bounceM/runM (Model.lean) -> py/model.py bounce_lean + jump (cycle/skip chain)  model_40361.py
- [x] 1RB0RB_1LB0LC_..._---1LB and 1RB0RB_1LC1RE_..._---1LC: Map.lean -> py/holemap.py
- [x] 1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA: Blocks.lean -> py/blockmap.py
- [x] 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD: MapThm.lean -> py/samplemap.py
- [x] 1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---: Sweeps.lean -> py/sweeps.py, c/msim.c
- [x] 1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB: DMMap/Map.lean -> py/emap.py
- [x] 1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA---: Cascade.lean -> c/cascade.c
- [x] 1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD: DMMap.lean -> c/orbit.c, yorbit.c
- [x] 1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE: Map/Doubling.lean -> c/fast.c
- [x] 1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC: Doubling.lean opIter -> c/odo.c
- [x] others: 1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD model.py; 1RB0LD_1LC1RD_..._1RA1LF macro/sweeps; 1RB0RB_1LC1RA.. reduced.c (3+1 machines);
  1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD orbit.py/xyz.c; 1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC map.py; 1RB1LE_1RC1LF_.. rmap.c;
  1RB1LF_1LC0RD_---1LA.. roundmap/zonemap; 1RB1LF_1LC1RD_1RA1LA.. stepmap/zonemap; 1RB1RA_0LC1LE.. walk.py; 1RB1RA_1LC0LF.. mrun.c;
  1RB1RD_1LC0RD.. roundmap.py; 1RB1RF_1LC---_1LE1RD.. emap.c; 1RB1RC_1LC0RE.. chain.py; 1RB1RC_1LC1LE.. orbit.py; 1RB1LC_1RC0RF.. m7fast.c;
  1RB0RF_1LC1RF_1RA0LD.. digits.py; 1RB0LF_1LC0RC.. digits.py; 1RB0LE_.. etc.

Done 2026-12-06: 26 scripts, 28 machines, 0 mismatches; patch merge-train/incoming/lean-ports-difftest-batch3.patch. Out of scope list: README note 10.
