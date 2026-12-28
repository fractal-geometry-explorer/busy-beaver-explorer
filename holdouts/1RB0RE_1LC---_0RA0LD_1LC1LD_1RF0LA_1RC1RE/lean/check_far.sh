#!/bin/bash
# The long runs of WallRunA.lean (this machine), WallRunF.lean and WallRunD.lean (the two holdouts with the same table), with
# compiled code loaded: 17 to 27 minutes each, 2 to 3 GB of memory.  Usage: check_far.sh [FILE...]
set -e
cd "$(dirname "$0")"
[ $# = 0 ] && set -- WallRunA.lean WallRunF.lean WallRunD.lean
../../../tools/lean/check_native.sh . "WallRows.lean WallRun.lean" "$@"
