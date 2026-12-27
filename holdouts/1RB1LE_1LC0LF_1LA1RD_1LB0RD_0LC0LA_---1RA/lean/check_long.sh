#!/bin/bash
# A long run with compiled code (LongRun.lean, 1 minute, 5 GB): no halt in the first 2^817512 steps.
set -e
cd "$(dirname "$0")"
ulimit -s unlimited || true  # the word is a list, and the functions on it are recursive
../../../tools/lean/check_native.sh . "Machine.lean Tokens.lean Runs.lean" LongRun.lean
