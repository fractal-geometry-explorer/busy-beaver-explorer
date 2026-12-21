#!/bin/bash
source ~/.elan/env
cd /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/cryptids
git checkout -q up43a2 || exit 3
t0=$(date +%s)
lake build $(cat /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/targetsSeg.txt) > /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/buildSegMain.log 2>&1
echo BUILD_RC $? SECS $(( $(date +%s)-t0 )) >> /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/buildSegMain.log
for m in $(grep '✖' /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/buildSegMain.log | grep -oE 'Building [^ ]+' | awk '{print $2}'); do LEAN_NUM_THREADS=1 lake build $m > /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/segm_$m.log 2>&1; echo "$m $?" >> /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/buildSegMain.log; done
lake build $(cat /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/targetsSeg.txt) > /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/buildSegMain2.log 2>&1; echo BUILD2_RC $? >> /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/buildSegMain.log
cp /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/AuditSeg.lean ./AuditSeg.lean
lake env lean AuditSeg.lean > /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/auditSegMain.out 2>&1
echo AUDIT_RC $? >> /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/auditSegMain.out
rm -f AuditSeg.lean
