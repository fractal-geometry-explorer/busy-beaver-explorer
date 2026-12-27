#!/bin/bash
# Check the long runs (LongBound.lean, SizesLong.lean) with compiled code: about 4 minutes, 5 GB of memory. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean EPhase.lean Blocks.lean ZeroRun.lean Sizes.lean" LongBound.lean SizesLong.lean
