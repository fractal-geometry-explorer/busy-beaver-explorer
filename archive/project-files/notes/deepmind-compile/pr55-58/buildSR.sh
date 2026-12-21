#!/bin/bash
set -ux
source ~/.elan/env
cd /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/cryptids
t0=$(date +%s)
lake build $(cat /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/targetsSR.txt) BusyBeaver.Bridge > /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/buildSR.log 2>&1
echo BUILD_RC $? SECS $(( $(date +%s)-t0 )) >> /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/buildSR.log
cp /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/AuditSR.lean ./AuditSR.lean
lake env lean AuditSR.lean > /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/auditSR.out 2>&1
echo AUDIT_RC $? >> /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/auditSR.out
