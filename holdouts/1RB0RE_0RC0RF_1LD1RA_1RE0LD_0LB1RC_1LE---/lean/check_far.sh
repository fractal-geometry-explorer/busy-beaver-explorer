#!/bin/bash
# Check the long run of the rebuild map (MapFar.lean) with compiled code loaded.
# LEAN_STACK_SIZE_KB: the longest transients recurse deeper than the default stack of Lean's threads allows.
set -e
cd "$(dirname "$0")"
export LEAN_STACK_SIZE_KB=${LEAN_STACK_SIZE_KB:-1000000}
ulimit -s unlimited 2>/dev/null || true
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rounds.lean Subround.lean Collapse.lean Run.lean Pass.lean General.lean Transient.lean Counter.lean Advance.lean Frame.lean Bits.lean Map.lean MapLong.lean" MapFar.lean
