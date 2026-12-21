# Stage law ported to the two-word sweeper siblings (9 Dec 2026, brainstorm-20-dec09 item 8)

Patch: merge-train/incoming/stage-law-sweeper-siblings.patch. not_halts_of_stage_changes proved (kernel) for
0LA, 0LC, 1LA, 1LE (E1 = 0RE: Stage.lean identical), 0LB, 0LE, 0RE--- (E1 = 0RA) and 1RB---_1LC0RF (F for E).
Key point for E1 = 0RA: a carry in the left words (digit 2, top) exits onto the event cell in A, not E. LInc
(D at e-1 -> A at e, with a 0 at e) covers both E1 values; lrows.py writes the five rows for any table.
Not ported: CWave/CWaveLaw/StageChange/StageTrans (CWave uses F0, which differs; rows v_A_01_EaBaBc, v_B_10_Bd missing).
Lean OOM note: run machine check.sh files one at a time (Cascade.lean needs several GB).
