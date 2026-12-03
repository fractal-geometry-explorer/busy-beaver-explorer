#!/bin/sh
# One chunk of the 0LB1LF run. First try a period skip on the checkpoint: if the left part of the tape
# repeats exactly (big counts aside) and a 50-period prediction matches direct simulation, jump ahead.
# Then run the chain-phase engine as before.
M=1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF
: > run.log
if [ -f "$LR_CKPT/state.txt" ]; then
  rm -rf ps; mkdir -p ps
  if CKPT="$LR_CKPT" timeout 120 ./rsim_chain $M periodskip ps 300000 50 > ps.log 2>&1 && LR_CKPT=ps ./rsim_chain $M ckcheck > /dev/null; then
    cp ps/state.txt "$LR_CKPT/state.txt"; echo "period skip: $(grep -E '^(period|skipped)' ps.log | tr '\n' ' ')" > run.log
  fi
fi
LIN=1 COMPG=1 QMOD=0 COMP=1 GEN=1 PMAX=60 MEMGB=12 exec ./rsim_chain $M chain 1e37 600 2 >> run.log 2>&1
