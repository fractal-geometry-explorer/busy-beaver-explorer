#!/bin/bash
# Check the long run (FarRun.lean) with compiled code. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Chain.lean Cases.lean Map.lean Orbit.lean Rare.lean Walk.lean" FarRun.lean
