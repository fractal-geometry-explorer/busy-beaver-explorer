#!/bin/bash
# check every learned rule file in leanfull/ with 3 parallel lean processes; one log per file
. /etc/profile.d/lean.sh
H=/home/user/busy-beaver-explorer/holdouts/1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF/lean
LL="$(dirname $(command -v lean))/../lib/lean"
cd "$(dirname "$0")"
ls P*.lean | xargs -P 3 -I{} bash -c "LEAN_PATH=$LL:/home/user/busy-beaver-explorer/tools/lean/out:$H/out lean {} > {}.log 2>&1; echo {} done \$? >> done.txt"
