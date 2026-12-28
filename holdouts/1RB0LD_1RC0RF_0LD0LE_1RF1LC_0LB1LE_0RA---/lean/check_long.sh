#!/bin/bash
# No halt in the first 10^4000 steps for the three holdouts with this table (RunLongA, RunLongB, RunLongD), with compiled
# code loaded (tools/lean/check_native.sh). About 6 minutes each. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Carry.lean Cycle.lean Wide.lean LeftEnd.lean Run.lean" \
  RunLongA.lean RunLongB.lean RunLongD.lean
