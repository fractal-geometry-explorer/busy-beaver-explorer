#!/bin/bash
set -eux
S=/tmp/claude-0/-home-user/95b3569e-c87a-537e-9f17-4e2e830d26f0/scratchpad
source ~/.elan/env
cd $S/cryptids
date
t0=$(date +%s)
lake build $(cat $S/targets37.txt) BusyBeaver.Bridge
echo BUILD_SECS $(( $(date +%s)-t0 ))
cp $S/Audit37.lean ./Audit37.lean
lake env lean Audit37.lean > $S/audit37.out 2>&1
echo AUDIT_DONE
