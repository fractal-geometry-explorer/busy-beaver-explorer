#!/bin/bash
# Check the halt (Halts.lean): one native_decide, evaluated with the compiled calculation loaded
# (tools/lean/check_native.sh).  About a minute, 1 GB.
set -e
cd "$(dirname "$0")"
LEAN=$(readlink -f "$(command -v "${LEAN:-lean}")"); export LEAN
export LEANLIB=${LEANLIB:-$(dirname "$LEAN")/../lib/lean}
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Feed.lean Series.lean Linear.lean" Halts.lean
