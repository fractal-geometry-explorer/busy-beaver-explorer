#!/bin/bash
source ~/.elan/env
cd /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/cryptids
for p in Main:up2f76 68:pr68; do
 n=${p%%:*}; r=${p##*:}
 git checkout -q $r || exit 3
 t0=$(date +%s)
 lake build $(cat /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/targets$n.txt) > /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/build$n.log 2>&1
 echo BUILD_RC $? SECS $(( $(date +%s)-t0 )) HEAD $(git rev-parse --short HEAD) >> /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/build$n.log
 cp /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/Audit$n.lean ./Audit$n.lean
 lake env lean Audit$n.lean > /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/audit$n.out 2>&1
 echo AUDIT_RC $? >> /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/audit$n.out
 rm -f Audit$n.lean
done
