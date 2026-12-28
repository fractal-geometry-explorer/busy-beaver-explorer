#!/bin/bash
# The long run (Far.lean), with compiled code loaded: about six minutes. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Frame.lean Visit.lean VisitSim.lean Bound.lean Auto.lean Table.lean Fast.lean Period.lean" Far.lean
echo "LONG RUN CHECKED"
