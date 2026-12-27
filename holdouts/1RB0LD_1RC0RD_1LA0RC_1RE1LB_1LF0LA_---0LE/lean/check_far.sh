#!/bin/bash
# The run that remembers the left part of the tape, with compiled code (FarRun.lean): no halt in the first 10^15 steps. About 12 minutes, 3.3 GB.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean MemoRun.lean" FarRun.lean
