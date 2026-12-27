#!/bin/bash
# The long run (Far.lean), with compiled code loaded: about two minutes. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Visits.lean" Far.lean
echo "LONG RUN CHECKED"
