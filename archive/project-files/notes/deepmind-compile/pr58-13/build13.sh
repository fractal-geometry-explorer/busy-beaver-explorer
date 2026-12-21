#!/bin/bash
source ~/.elan/env
cd /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/cryptids
t0=$(date +%s)
lake build $(cat /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/targets13.txt) > /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/build13.log 2>&1
echo BUILD_RC $? SECS $(( $(date +%s)-t0 )) >> /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/build13.log
cp /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/Audit13.lean ./Audit13.lean
lake env lean Audit13.lean > /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/audit13.out 2>&1
echo AUDIT_RC $? >> /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/audit13.out
