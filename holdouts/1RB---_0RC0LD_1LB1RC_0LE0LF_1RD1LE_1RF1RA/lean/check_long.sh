#!/bin/bash
# The long run (CutLong.lean, native_decide) with compiled code loaded: tools/lean/check_native.sh.  About 4 minutes.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean BPieces.lean Blocks.lean Series.lean CutRun.lean" CutLong.lean
