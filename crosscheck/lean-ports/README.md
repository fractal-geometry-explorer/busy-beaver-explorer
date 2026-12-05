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

## Running

```
sudo bash scripts/setup-lean.sh && . /etc/profile.d/lean.sh
python3 crosscheck/lean-ports/f05_family.py
python3 crosscheck/lean-ports/superrun_1RB1RA_1RC1LB.py
...
```

Each script prints one line per machine with the count of inputs compared and of mismatches (and the first few
mismatches, if any). Building a machine's Lean folder takes from half a minute to seven minutes; run the builds one
after another (each `check.sh` also rebuilds the shared `tools/lean/out`). The longest test here takes about eight
minutes.
