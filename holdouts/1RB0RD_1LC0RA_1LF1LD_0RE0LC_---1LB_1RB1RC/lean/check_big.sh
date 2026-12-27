#!/bin/bash
# The long runs of LongRunFar.lean with compiled code loaded. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Sweep.lean Orbit.lean Cert.lean Event.lean Ends.lean Twin132695.lean Powers.lean LongRun.lean" LongRunFar.lean
