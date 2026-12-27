#!/bin/bash
# A long run of the simulator with compiled code (LongRun.lean, 5 minutes, 1 GB): no halt in the first 2^44592 steps.
set -e
cd "$(dirname "$0")"
ulimit -s unlimited || true  # the word is a list, and the functions on it are recursive
../../../tools/lean/check_native.sh . "Machine.lean Tokens.lean Jumps.lean Runs.lean" LongRun.lean
