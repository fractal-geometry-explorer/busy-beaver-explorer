#!/bin/bash
# The run that remembers the right part of the tape, with compiled code (FarRun.lean): no halt in the first 10^14 steps. About 10 minutes, 2.2 GB.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean MemoRun.lean" FarRun.lean
