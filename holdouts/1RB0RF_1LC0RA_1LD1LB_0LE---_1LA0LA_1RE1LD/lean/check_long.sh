#!/bin/bash
# Check the long runs (LongBound.lean) with compiled code: about 3 minutes, 5 GB of memory. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean EPhase.lean Blocks.lean ZeroRun.lean" LongBound.lean
