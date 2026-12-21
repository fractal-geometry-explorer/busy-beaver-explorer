# Machine 2 (1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA): run toward the 8th right-end event, PARKED 2 Dec 2026

Thread: "Level skip for machine 2 descents". Parked at the person's request after the run stalled.

## State
- Long-run job: `/mnt/project-files/jobs/1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA-8th-right-end/`, marked STOP
  (`longrun.py retry <job>` to undo). Newest generation 00000522 = phase 93,861 (ck.pkl gz state, log.pkl phase log,
  start2.pkl start word; ~149 MB). Job src run.sh was edited to LSA_EVERY=1 (checkpoint every phase).
- Manually published generations along the way: 00000455 (reseed from a phase-91,685 checkpoint to get past a stall
  at 91,688) and 00000498 (local run while project storage was full, phase 93,387).
- Code: twin folder `holdouts/1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA/py/` (geng.py, lsa_*.py). The job's src
  copy is the same code plus run.sh/verify.py; lsa_eater.py in the repo now has LSA_SCLIMIT / LSA_SCLOG knobs
  (default budget unchanged at 10^7).

## Why it is parked
- Ladder levels ran out ~phase 91,677 (0 levels, bottom word 233,496 tokens); phases went from seconds to minutes.
- Phase 93,862: find_phase finds no regular eater, hits are fed in batches (lsa_region.feed / ladder apply);
  >2 h in the job, 50 min in a test, not finished. Chunks are <=2 h and save only between phases, so the job
  cannot pass it.
- Lowering the super-cycle search budget to 10^5 (LSA_SCLIMIT=100000) makes the failing searches cheap but the
  phase still does not finish. Successful searches used <=980 work units over 248 sampled phases.

## To resume
See the README section "Parked: the run toward the eighth right-end event" of the machine for next steps
(a skip rule for this regime, mid-phase checkpoints, symbolic checks of the observed laws, a Lean evaluator).
Debug harness used: a spy thread printing stacks of the lsa_run thread every DT seconds (sys._current_frames);
py-spy does not work with this Python.
