#!/bin/bash
# The long run in blocks (WaysLong.lean, 10^10000 steps), with compiled code loaded for native_decide (tools/lean/check_native.sh).
# About 4 minutes.  Written by holdouts/ways_deep.py.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean BlockWays.lean" WaysLong.lean
