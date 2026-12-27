#!/bin/bash
# The long run of the proved round map (RoundLong.lean: 2^26 rounds, no halt in 2^(10^8,384,490) steps), with compiled
# code loaded for native_decide (tools/lean/check_native.sh).  About 5 minutes and 1.4 GB of memory.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean RoundMap.lean BlocksLast.lean Drain.lean TailBound.lean RoundRun.lean" RoundLong.lean
