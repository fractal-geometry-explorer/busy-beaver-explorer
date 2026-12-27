#!/bin/bash
# 1.2·10^7 steps of the jumped map, with compiled code (Long.lean): no halt in the first 10^320000 steps.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean DMRules.lean DMMap.lean Width.lean" Long.lean
