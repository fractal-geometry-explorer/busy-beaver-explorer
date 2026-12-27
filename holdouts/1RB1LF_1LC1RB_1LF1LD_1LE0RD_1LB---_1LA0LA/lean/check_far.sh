#!/bin/bash
# The long run (Far.lean), with compiled code loaded: about five minutes, 4 GB. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
ulimit -s 1000000 2>/dev/null || ulimit -s "$(ulimit -H -s)" || true
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Visits.lean" Far.lean
echo "LONG RUN CHECKED"
