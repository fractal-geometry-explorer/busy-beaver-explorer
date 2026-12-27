#!/bin/bash
# 9·10^9 applications of G with step counts, with compiled code (Long.lean): no halt in the first 2·10^26 steps.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Leaves.lean Map.lean Cost.lean" Long.lean
