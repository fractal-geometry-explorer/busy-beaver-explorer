#!/bin/bash
source ~/.elan/env
cd /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/cryptids
export LEAN_NUM_THREADS=1
for m in M_1RB0LE_1RCHHH_0RD0RE_1LE0RB_0LA0LF_0RC0LD M_1RB0LD_0RC0RF_1LD0RB_1LEHHH_0LA0LB_0LE0RA M_1RB0LD_1RC0RD_1LA0RC_1RE1LB_1LF0LA_HHH0LE; do
 ( while sleep 20; do free -m | awk 'NR==2{print $3}'; done ) > /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/mem_$m.txt & W=$!
 lake build BusyBeaver.BB6.Accelerations.SegmentedReduction.$m.Proof > /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/seg3_$m.log 2>&1; echo "$m $?"
 kill $W
done
