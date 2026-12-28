#!/bin/bash
# Check LongRun.lean (no halt in 10^20000 steps) with compiled code: about 10 minutes.  Not part of check.sh.
# LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean MainLoop.lean Rounds.lean PassForm.lean Long.lean" LongRun.lean
