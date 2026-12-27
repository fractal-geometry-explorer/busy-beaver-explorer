#!/bin/bash
# Check lean/LossBoundRun.lean (seconds) and lean/LongRun.lean (10^13 steps; about 9 minutes), or the files given, with the program of
# lean/RunMap.lean compiled. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean RunMap.lean RunMapProof.lean LossBound.lean" ${@:-LossBoundRun.lean LongRun.lean}
