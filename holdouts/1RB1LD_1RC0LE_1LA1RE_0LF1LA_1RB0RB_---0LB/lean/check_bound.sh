#!/bin/bash
# No halt in 2·10^33 steps (Bound.lean), with compiled code loaded for its native_decide (a run of about
# 5.8·10^8 signals); not part of check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean LeftEnd.lean Counter.lean Era.lean Jumps.lean" Bound.lean
