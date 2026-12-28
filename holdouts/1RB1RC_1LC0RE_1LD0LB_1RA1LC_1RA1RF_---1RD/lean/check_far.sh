#!/bin/bash
# The long run (Far.lean), with compiled code loaded: two minutes. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Frame.lean Visit.lean VisitSim.lean Bound.lean Answer.lean ChainCells.lean Chain.lean Epoch.lean" Far.lean
echo "LONG RUN CHECKED"
