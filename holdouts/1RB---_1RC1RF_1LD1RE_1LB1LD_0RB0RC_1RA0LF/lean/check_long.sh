#!/bin/bash
# Long runs of the four machines with this table, compiled code (LongRun.lean, 90 seconds, 6 GB): no halt in the first
# 2^258047 steps.
set -e
cd "$(dirname "$0")"
ulimit -s unlimited || true  # the word is a list, and the functions on it are recursive
./check.sh > /dev/null       # the files that LongRun.lean imports and that need no compiled code
../../../tools/lean/check_native.sh . "Machine.lean MirrorMachine.lean Digits.lean" LongRun.lean
