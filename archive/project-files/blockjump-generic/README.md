# Generic blockjump (block-cycle accelerator), any two-symbol machine

Generalised from holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---/py/blockjump (same algorithm; the machine is now a
parameter, `sideacc.set_machine(m, watch)`). Will land in the repo as tools/py/blockjump/.

    python3 run.py MACHINE TMAX log.txt [start-file] [--wall SECONDS] [--watch E1,D0]
    python3 sweep.py machines.txt out.json --wall 120 --hard 200 [--shard i/n]   # also a longrun job
    python3 validate.py out.json         # recorded T lines vs plain C simulation (tapeat.c)

Log lines: R (a direct round started), J (a jump), T (tape after a jump: step, leftmost cell, head, state, near-miss
count, cells), N (round with no jump), E1 (each watched transition with context), HALT.
Regression: on 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA--- the first 15 jumps match the C-validated tapes (to 6.65e11).
Sweep of all 495 open holdouts: longrun jobs blockjump-sweep-open-s0..s3.
