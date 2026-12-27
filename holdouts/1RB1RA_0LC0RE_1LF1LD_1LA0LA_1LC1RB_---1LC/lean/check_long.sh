#!/bin/bash
# 6·10^9 visits with step counts, with compiled code (Long.lean): no halt in the first 10^28 steps.
# About 35 minutes: past 30 minutes, run it under the longrun tool (/mnt/project-files/notes/long-runs.md).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Map.lean Doubling.lean Cost.lean" Long.lean
