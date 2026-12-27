#!/bin/bash
# The long run of the proved phase map (PhaseLong.lean: 2^25 phases, no halt in 10^11,817,000 steps), with compiled
# code loaded for native_decide (tools/lean/check_native.sh).  About 2 minutes and 7 GB of memory.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Phase.lean PhaseMap.lean PhaseRun.lean" PhaseLong.lean
