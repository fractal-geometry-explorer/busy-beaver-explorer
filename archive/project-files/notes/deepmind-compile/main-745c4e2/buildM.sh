#!/bin/bash
set -ux
source ~/.elan/env
cd /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/cryptids
t0=$(date +%s)
lake build $(cat /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/targetsM.txt) BusyBeaver.Bridge > /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/buildM.log 2>&1
echo BUILD_RC $? SECS $(( $(date +%s)-t0 )) >> /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/buildM.log
cp /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/AuditM.lean ./AuditM.lean
lake env lean AuditM.lean > /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/auditM.out 2>&1
echo AUDIT_RC $? >> /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/auditM.out
