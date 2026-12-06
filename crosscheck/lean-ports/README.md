# Lean maps against the ports that ran them (differential tests)

Many deep claims in this repository rest on a map proved in Lean (the machine halts if and only if the map's orbit
does something), but the deep run itself was done by a Python or C **port** of that map: hand-written, faster,
often with extra acceleration (blocks of steps at once, memo tables, run-length lists). A port that silently
differs from the Lean definition would make the bound a bound for a different map. The engine-against-engine
cross-checks compare simulators with each other; these tests compare each port with the **Lean definition itself**,
evaluated by Lean (`#eval` on the compiled modules of the machine's folder), on the same inputs.

Each script builds the machine's Lean files if needed (its `lean/check.sh`), writes a scratch Lean file that imports
the module and prints the map's values, runs the port on the same inputs, and compares the printed results.
`leanrun.py` is the shared part (needs `lean` 4.34.0 as installed by `scripts/setup-lean.sh`; inputs go to Lean as a
file, so input lists of any length work).

## Results

No mismatch so far. Every row compares Lean's own evaluation of the map with the port's output, value by value.

| Machine(s) | Lean map | Port behind the deep claim | Inputs compared | Mismatches | Script |
|---|---|---|---|---|---|
| the 40 machines of the nested block counter (F05) | `go`, `goT`, `clean` (lean/Family.lean) | py/cf.py (used by hybrid.py and f05_run.py for every clean visit) | 6,290 lists (2,442 clean): every list of length 1 to 3 in a box, 3,000 random near-clean lists to length 5 | 0 | `f05_family.py` |
| 1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB | `event` (lean/Events.lean) | c/evmap.c (with the era skip), the 10^316447 run | the orbit's state digest after k events, 213 values of k to 200,000 | 0 | `evmap_134427.py` |
| 1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB | `superstep` (bb6-1RB1RA_1RC1LB/lean/Wave.lean) | c/superrun.c, direct and table mode (2.7·10^49 steps) | every tape of the first 3,000 super steps; all 10 left-end returns (super step, d1, m) to 3·10^7 super steps | 0 | `superrun_1RB1RA_1RC1LB.py` |
| 1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB | `passC` (bb6-1RB1RA_1LC1LD/lean/Count.lean) | `pass_counted` in py/twoblock.py (10^16 steps) | the first 20,000 passes from `K [10] 2` (blocks, last block, steps); 3,000 random pass starts | 0 | `passC_1RB1RA_1LC1LD.py` |
| 1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA | `next` (lean/Map.lean) and `nextAll` (lean/MapAll.lean) | `step` in py/emap.py (`far`, 10^6 passes) | 18,062 events (every U/V(a, b) with a < 80, b < 90; 4,000 random to 10^6; 406 of them through `emap.direct`); the orbit from U(4, 3) to 10^5 map steps | 0 (see note 1) | `emap_13743.py` |
| 1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB and 1RB1LA_1LC0RE_---0LD_1RE0LF_1RA1RE_1LA0LB | `GA` (lean/Map.lean of each) | c/vsa.c, SIB = 0 / 1 (1.5·10^24 steps); `G(x, fast=True)` in py/vmap.py | 200,000 GA steps each (ones, block counts, top block after every step); the full node for the first 20,000 | 0 | `vsa_52677.py` |
| 1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC--- | DeepMind's `next` (lean/DMMap.lean) | c/fast.c (left steps jumped by affine tables, sweeps at once; 1.81·10^24 map steps) | the state and map-step count at 306 walls to wall 8,000 (5·10^7 map steps, Lean one step at a time) | 0 | `dm_9516.py` |
| 1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD | `jump` (lean/Jump.lean); `cpass` iterated as in `orb` (lean/Close.lean) | c/frun.c (`trace`); c/crun.c (`lean K`) | the first 20,000 jumps (frame and frame count); the state and frames after K closed passes, 109 values of K to 10^6 (Lean's own `orb_frames` already checks 10^8) | 0 | `close_97525.py` |
| 1RB1RA_0LC1RF_0LD1LD_1LE1LC_0RB0RA_---1RE | `sweep` (lean/Macro.lean) | py/fastrun.py (run-length blocks, many visits at once; 10^4000 steps) | the block list at 2,008 visits to visit 2·10^6 (every visit to 2,000) | 0 | `fastrun_41677.py` |
| 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF and its twin 1RB1RC_1LC0LE_1RD1RC_1LB0RA_---0LF_1RD1LF | `next` (lean/Wave.lean of each) | py/fast.py (Hashlife-style memo, one jump per left-end visit; 9·10^52 steps); py/model.py | the digits after each of the first 3,000 cycles (model.py) and at the 8 fast.py events to cycle 125,871,769 | 0 | `fast_141118.py` |
| 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC | `op` (lean/Rules.lean, the rules on A(a, b)) | c/abfast.c (blocks of up to 48 visits), behind the halt at visit 79,859,656,218,973 | 7 segments of 2·10^7 visits (from A(2, 9) and from six logged states with a + b near 10^14, where abfast takes blocks of 32 to 48), the state every 10^5 visits; the last logged visit before the halt and the halt itself | 0 | `abfast_8084.py` |
| 1RB1RA_1LC1LB_1RE0LD_1RA0LB_---0RF_1RC0RA | `G` (lean/Map.lean) | c/gs.c (2.6·10^27 steps); `G` in py/gmap.py | 300,000 G steps (ones, blocks, mode, left blocks, head block after every step); the full node for the first 20,000 | 0 | `gs_139325.py` |
| 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB--- | `f` (lean/Cascade.lean, SOC23 cascade rounds) | `round_map` in py/model23.py | 1,367 rounds (every L <= 9 with X < 2^(L+1), 1,000 random with L <= 18, within a fuel of 10^6 steps; 1,668 more ran out of fuel and are counted, not compared) | 0 | `cascade_soc23.py` |
| 1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE | `next` (lean/Phases.lean); `Tent.op` (lean/Tent.lean) | c/framemap.c (2.9·10^21 frames; its cases generated from the Lean files, its sweep acceleration hand-written); c/rounds.c (2·10^13 rules) | every frame of the first 200,000 (`dump`); 1,002 checkpoints of the accelerated run to frame 3·10^7; the first 200,000 rules from B(1, 0) | 0 | `framemap_151878.py` |
| 1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE, 1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE, 1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE, 1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE | `next` (lean/Phases.lean of each) | tools/c/doubling_phases.c (machines 1 to 4) | every phase below 10^5 and the state after 10^5, 3·10^5 and 10^6 phases, each machine | 0 | `doubling_phases.py` |
| 1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD | `next` (lean/Phases.lean) | c/psq.c (10^11 phases) | every phase below 3·10^5; the phase after 10^6, 3·10^6 and 10^7 | 0 | `psq_149707.py` |
| 1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA | `F` (lean/Map.lean) | c/orbit.c (10^8 returns) | every return to S up to 20,000 and every 1,000th to 3·10^6 (return count, X, node count) | 0 | `orbit_90097.py` |
| 1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA | `visit` (lean/Visit.lean) | py/runstack.py with its bulk `sweep` (`visit.py epochs`, 100,000 epochs) | the run list at every visit to 30,000 (one visit at a time) and at the 44 visits the sweeping simulator stops at in that range | 0 | `visit_175628.py` |
| 1RB---_1RC0RD_1RD1RA_1LE1RB_0LF0LE_1RF0RD | `phase` (lean/Orbit.lean) | c/phasefast.c (10^10 overflows) | (M, j) and the whole string X at each of the first 5,000 overflows | 0 | `phasefast_140108.py` |
| 1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB | `nxt` (lean/Era.lean) | c/erarun.c (10^10 eras) | the list after each of the first 300,000 eras | 0 | `erarun_110453.py` |
| 1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA, 1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE, 1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD, 1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE, 1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE | `mapc` (lean/Map.lean), `next` (lean/Round.lean), `next` (lean/Macro.lean), `f` (lean/Map.lean), `next` = `ph` (lean/Phase1.lean) | tools/c/redmaps.c (GMP; the long orbit runs of all five, 3·10^7 map steps for the fourth) | the state before each of the first 20,000 map steps, each machine; for the fifth only the first 31 steps (see note 5) | 0 | `redmaps_lean.py` |
| 1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE | `pstep` (lean/Macro.lean) | `closed` in py/macro.py (position and step count; `macro.py far 1e5`) | `pstep n` for every n <= 100,000 (position, steps, halts); the first 3,000 rounds of the orbit of 4 | 0 | `pstep_50372.py` |
| 1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB--- | `bounceM`, `runM` (lean/Model.lean) | `bounce_lean` and `jump` in py/model.py (behind skip.py, cycle.py, aphase.py, rightpart.py: 1.9·10^10 rounds) | every bounce of the orbit to 50,000; 20,000 random single bounces (1,564 halts); 19,160 jumps of 2 to 2,000 bounces | 0 | `model_40361.py` |
| 1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB and 1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC | `f`, `cost`, `orb` (lean/Map.lean of each) | `rule` and `hmap` in py/holemap.py (30,000 map steps) | 22,500 rule-table entries each (50 and 150 halting); the orbit at every n to 30,000 (N with about 1,850 digits) | 0 | `holemap_pair.py` |
| 1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA | `next` (lean/Blocks.lean) | `nxt2` in py/blockmap.py (10^8 frames; the reference of the zigzag C run) | the frame after every map step to 20,000 and every 1,000th to 2·10^6 (21,980 frames); one step from 30,000 random frames (5,537 critical) | 0 | `blockmap_15414.py` |
| 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD | `mstep`, `orbit` (lean/MapThm.lean) | `step` and the accelerated `orbit` in py/samplemap.py (10,000 rounds) | 435 orbit samples to round 30; 39,953 accelerated states to round 10,000; 28,800 grid values; 17,940 B-phase shortcuts | 0 | `samplemap_26350.py` |
| 1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB | `emap`, `ostep` (lean/Map.lean, lean/Orbit.lean) | `step` in py/emap.py (`far`, 10^6 map steps) | 40,000 grid values; 2,580 orbit points from (4, 124, 9008) to E-step 60,000, the run's start among them | 0 | `emap_48788.py` |
| 1RB0LE_0RC0RD_1LC0RB_0RE1RD_1LF1LE_0LA--- | `F`, `orbit` (lean/Cascade.lean) | c/cascade.c (6·10^10 rounds) | the list after every map step to 10^5 and every 1,000th to 10^7 (109,900 lists) | 0 | `cascade_95916.py` |
| 1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE | `F` (lean/Map.lean) | c/fast.c (10^11 operations) | every visit to 20,000 and every 100th to 60,000 (20,400 visits) | 0 | `fast_21883.py` |
| 1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC | `op`, `opIter` (lean/Doubling.lean) | c/odo.c (10^11 operations, 54 resets) | every visit to 10^5 and every 100th to 5·10^6 (149,000 visits) | 0 | `odo_50923.py` |
| 1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD | `nxt`, `orbit` (lean/Model.lean) | c/xyz.c (9,500 rounds; bulk rules as whole runs) | 118,158 jump states (from the start and 40 jumps from each of 3,000 random states), each one a state Lean's `nxt` passes; 10 round values | 0 | `xyz_28830.py` |
| 1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC | DeepMind's `next` (lean/DMMap.lean) | `F` in py/map.py (3·10^8 iterations) | 102,900 orbit states (every one to 10^5, every 1,000th to 3·10^6); 69,620 single steps (59 halting) | 0 | `dmmap_113170.py` |
| 1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC | DeepMind's `next` iterated over a round (lean/DMMap.lean) | `next_round` in py/roundmap.py (10^6 rounds) | 27 rounds of the orbit (3·10^7 DM steps); 42,500 single rounds (497 halting) | 0 | `roundmap_135376.py` |
| 1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE | `next` = `phase 1`, `orbit` (lean/Orbit.lean) | `step` in py/orbit.py, a closed form (10^6 rounds) | 204,992 single rounds (every N from 8 to 200,000 and 5,000 random N of up to 4,000 bits; 14 halting); 5,000 rounds of the orbit (N of 3,351 bits) | 0 | `orbit_167198.py` |
| 1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC | `next`, `orbit` (lean/Round.lean) | `orbit` in py/orbit.py (10^6 rounds) | `orbit N` for every N to 2,000 and N = 10^4, 3·10^4, 10^5, 3·10^5 | 0 | `round_91443.py` |
| 1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB | `next`, `orbit` (lean/Macro.lean) | `next_` in py/orbit.py (the fuel criterion, 138 applications) | 160,000 grid values; 30,000 orbit steps | 0 | `macro_48709.py` |
| 1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA | `next`, `orbit` (lean/Map.lean) | `nxt` and the stretch-accelerated `orbit` in py/map.py (four budgets) | 321,239 single maps and stretches; 61 cycles of the orbit (3·10^7 map steps) | 0 | `map_74998.py` |
| 1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE | `next`, `orbit` (lean/Map.lean) | `nxt` and the jumping `orbit` in py/map.py (four budget ends) | 129,600 grid values (11,091 stuck, 87 halting); 138 orbit states with a <= 3 (3·10^7 rounds) | 0 | `map_20053.py` |
| 1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB | `emap`, `orbit` (lean/Map.lean) | c/emap.c (40,000 epochs; drain runs at once) | 119,547 jump states (from D(3, 0) and 40 jumps from each of 3,000 random states), Lean after exactly the C program's step count; 12 epoch values | 0 | `emap_132148.py` |
| 1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD | `F` (lean/Collatz.lean) | c/doucette.c (3·10^6 terms, multi-precision) | every term to 20,000 and every 1,000th to 3·10^5 (low 64 bits, bit length, largest v so far) | 0 | `doucette_101957.py` |
| 1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF | `mstep`, `mcost` (lean/Macro.lean, lean/Reduce.lean) | c/sweeps.c (10^11 sweeps) | every sweep to 200,000 (step count, block count, first three blocks) and the final block list | 0 (see note 7) | `sweeps_141594.py` |
| 1RB1LF_1LC0RD_---1LA_0LA0RE_1LA1RA_1LB0LD | `roundMap`, `orbit` (lean/Reduction.lean) | `tail_map` in py/zonemap.py and the table py/gentab.py writes for c/r3orbit.c (2^32 rounds) | 53,661 table entries of the first 20,000 rows (17,887 tails, 12 halting), Lean against tail_map and the table against tail_map; the orbit from (11, empty tail) for 40,000 rounds | 0 | `zonemap_176107.py` |
| 1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC | `stepMap` (lean/Reduction.lean); `mstepN`, `morbit` (lean/Model.lean) | `step_map` in py/zonemap.py (40,000 steps); `stepN` in py/stackmodel.py (3·10^6 steps) | every step of the step map to 40,000; the model orbit at every step to 20,000 and every 100th to 3·10^5 (22,800 states) | 0 | `stepmap_3292.py` |
| 1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD | `next` (lean/Wave.lean) | `cycle` in py/model.py (10^7 cycles) | the digit list after every cycle to 10^5 and every 1,000th to 3·10^6 (102,900 lists); one cycle from 50,000 random lists | 0 | `wave_100296.py` |
| 1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA | `phase`, `phaseSteps` (lean/Resets.lean); `fd` (lean/DigitMap.lean) | `step` in py/m7map.py (level 1, 2177 phases); py/orbitfast.py (the orbit of 22, 10^8 steps) | 61,995 phase-table entries with their step counts (28,005 more are `none` in Lean); all 2,177 phases of level 1 with the summed step count (n to 772 digits); the digit orbit of 22 for 10^5 steps (every r, x mod 10^20 at every 1,000th) | 0 | `phase_66813.py` |
| 1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD | `bounceM`, `runM` (lean/Counter.lean, lean/Model.lean) | `bounce` and `jump` in py/model.py (`far`, about 10^89 bounces) | every bounce of the orbit to 20,000; 1,415 jumps of 1 to 1,000 bounces (at orbit states to 2,000); 50,000 random single bounces (617 halt, 19,619 stuck) | 0 | `gaps_58767.py` |
| 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD--- | `ordinary` (lean/Macro.lean) | `step` in py/counters.py (longrun.py: 10^8 visits; accel.py: 10^1757) | every visit of the run to 3·10^5 and 88,374 random lists: `none` exactly at the 24,476 rebuilds, the same list at the 363,898 ordinary visits | 0 | `counters_16609.py` |
| 1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA (Antihydra) and 1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA | `nxt`, `orbit` (lean/Macro.lean); `next`, `orbit` (lean/Macro.lean, lean/Reduction.lean) | `nxt` in py/walk.py (10^6 walk steps); the loop of py/orbit.py (10^5 rounds) | every point of both walks to 3·10^5 (exact to 3,000, then mod 10^12 with parity and counter exact; numbers to about 53,000 digits); `orbit 2000` evaluated directly | 0 | `antihydra_pair.py` |

Notes.

1. 1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA: on the 258 inputs with a = 0 or b = 0 Lean's `next` is `none`
   (outside the map) while `emap.step` has rules of its own there. The orbit never gets there (`orbit_inv`: a stays
   even and at least 2, b at least 1), so this does not touch the bound; those inputs are counted, not compared.
2. The three machines of the F05 group with a different visit cost (1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---,
   1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RB---, 1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---) have the same `go` and `clean`
   but their own `goT` (3b + 8, 13, 19, ... instead of 3b + 6, 9, 15, ...), so `cf.steps` is not their step count.
   None of the three is run by hybrid.py or f05_run.py (their deep runs are direct simulations, `far.py`), so no
   bound uses `cf.steps` for them.
3. A control is worth running once per script when it is changed: shifting the port's count by one (for example
   `evmap -n k+1` against Lean's k) must give mismatches everywhere, and does for `evmap_134427.py`.
4. The sweeping run-stack simulator of 1RB1RE_1LC1LB_1LE0LD_1LE1LC_0RF1RA_---1RA stops at few visits (a sweep jumps
   up to thousands at once), so `visit_175628.py` also compares the same simulator without sweeps at every visit.
5. 1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE: Lean's `ph` recurses about n/4 deep, so it is evaluated only while
   n < 10^7; the C program uses the closed form (`re1`), whose agreement with `ph` for every n is not what is
   tested here beyond those 31 steps.
6. Out of scope, with the reason. 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RF0LE_1RA---: its round map F is in Coq (busycoq
   PR 40), not Lean; `c/fq.c` was checked against `py/F25.py`. 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC: the deep
   run (`py/accel.py`, 10^210 steps) is a machine simulator with proved jumps, not a port of the Lean event map, so
   comparing them is an engine cross-check. 1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---: its Lean folder does not
   build with this toolchain (undefined `initialize_TM_MacroRules`). The vampire family (O1 to O4) is parked.
7. **Finding (harmless): c/sweeps.c of 1RB0LD_1LC1RD_0LE1LA_0RB1RD_---0LF_1RA1LF counts one step too few.** It
   starts its count at 6 at the first gap, which the machine reaches after 7 steps (`init_gap`, kernel; a direct run
   agrees: the end of sweep 0 is step 33, sweeps.c says 32). Every later count carries the same offset, so its bound
   "no halt in 1.95·10^22 steps" is one step short of what was run: conservative, nothing to retract.
   `sweeps_141594.py` compares the C count plus one.
8. Normal forms and correspondences, each an equality of tapes or of the maps' own coordinates, stated in the
   script's docstring: Lean's block lists may end in empty blocks (`blk (L ++ [0]) = blk L`) that blockmap.py drops
   (`blockmap_15414.py`); DeepMind's states A(a, b), B(a, b, c) against map.py's lists, with the intermediate
   A(a, 0) stepped over (`dmmap_113170.py`); the nodes `rs n` of Lean's orbit that fast.c folds into its visits
   (`fast_21883.py`); stackmodel.py keeps the top of its stack last (`stepmap_3292.py`); Antihydra's variant writes
   Z k as (k - 1, -1) in py/orbit.py (`antihydra_pair.py`). Where a port prints only statistics (cascade.c, xyz.c,
   emap.c, doucette.c) the script compiles a copy with one added print line and checks with difflib that nothing
   else changed; where a Python orbit loop is inline (samplemap.py, both map.py, orbit.py of the variant) it is
   transcribed line for line.
9. 1RB0RF_1LC1RF_1RA0LD_0LC0RE_1LD---_0RC0RD: on random gap lists where the scan runs off the end of the list,
   model.py's `bounce` raises an error and Lean's `bounceM` says `stuck`; both stop the run, and the run never
   gets there. 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---: Lean proves only the ordinary visits (`ordinary` is
   `none` at the rebuilds, and the script checks that it is `none` exactly there); counters.py's rebuild rules and
   its step counts were checked against the machine (README of the machine), not against Lean.
10. Out of scope in batch 3, with the reason (engines are cross-checked elsewhere, not ported maps):
    the deepest bounds of both Antihydras (region-memo engine regaccel.py; `antihydra_pair.py` tests only their
    walks); 1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE (lean/TimerMap.lean is arithmetic on a fitted timer map; the
    deep runs are msim.c and the condition-macro engine); 1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---1RD (lean/Edge.lean
    is a closed tape language, chain.py has no Lean counterpart) and its two siblings ending ---0RC and ---1RE (no
    Lean map); 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA and 1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD--- (their
    Sweeps.lean files are rule theorems, the runs are macro4.py, msim.c and regaccel.py);
    1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD (c/orbit.c and c/yorbit.c simulate the machine on run-length tapes,
    not DeepMind's map); the machines run by mrun.c and reduced.c (macro simulators);
    1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA (no deep bound rests on its map).

## Running

```
sudo bash scripts/setup-lean.sh && . /etc/profile.d/lean.sh
python3 crosscheck/lean-ports/f05_family.py
python3 crosscheck/lean-ports/superrun_1RB1RA_1RC1LB.py
...
```

Each script prints one line per machine with the count of inputs compared and of mismatches (and the first few
mismatches, if any). Building a machine's Lean folder takes from half a minute to seven minutes; run the builds one
after another (each `check.sh` also rebuilds the shared `tools/lean/out`). The longest tests here take about 25 minutes
(`redmaps_lean.py` with all five maps; pass map names, e.g. `redmaps_lean.py 20000 re0,re1`, to split it).
`antihydra_pair.py 300000` (its row in the table) took 40 minutes, so its default is 10^5; `sweeps_141594.py` takes 15
minutes. One `#eval` over very many inputs slows down more than linearly, so `counters_16609.py` sends its inputs
to Lean in chunks of 20,000.
