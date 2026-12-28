#!/bin/bash
# A long run with compiled code (LongRun.lean, 5 minutes, 1 GB): no halt in the first 2^6000 steps.
set -e
cd "$(dirname "$0")"
ulimit -s unlimited || true  # the program goes along the tape recursively
../../../tools/lean/check_native.sh . "Machine.lean Stream.lean" LongRun.lean
