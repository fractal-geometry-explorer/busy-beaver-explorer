#!/bin/bash
cd /home/user/busy-beaver-explorer/holdouts/1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC/lean
. /etc/profile.d/lean.sh 2>/dev/null
LEANLIB="$(dirname "$(command -v lean)")/../lib/lean"
LEAN_PATH="$LEANLIB:/home/user/busy-beaver-explorer/tools/lean/out:$PWD/out" timeout 600 lean "$1" 2>&1 | head -${2:-20}
