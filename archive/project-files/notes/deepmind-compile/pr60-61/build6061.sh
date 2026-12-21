#!/bin/bash
source ~/.elan/env
cd /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/cryptids
for p in 60 61; do
 git checkout -q pr$p || exit 3
 t0=$(date +%s)
 lake build $(cat /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/targets$p.txt) > /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/build$p.log 2>&1
 echo BUILD_RC $? SECS $(( $(date +%s)-t0 )) HEAD $(git rev-parse --short HEAD) >> /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/build$p.log
 cp /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/Audit$p.lean ./Audit$p.lean
 lake env lean Audit$p.lean > /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/audit$p.out 2>&1
 echo AUDIT_RC $? >> /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/audit$p.out
 rm -f Audit$p.lean
done
