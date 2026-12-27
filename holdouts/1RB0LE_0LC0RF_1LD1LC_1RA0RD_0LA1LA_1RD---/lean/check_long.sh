#!/bin/bash
# The long run (StreamLong.lean, 10^17 steps, 11 minutes), with compiled code loaded for native_decide (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Level.lean Source.lean Blocks.lean Stream.lean" StreamLong.lean
