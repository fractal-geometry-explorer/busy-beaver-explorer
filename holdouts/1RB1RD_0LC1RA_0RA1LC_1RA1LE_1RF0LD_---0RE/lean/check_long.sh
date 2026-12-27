#!/bin/bash
# 8·10^9 phases with step counts, with compiled code (Long.lean): no halt in the first 2·10^27 steps.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean EPhase.lean Pieces.lean Norm.lean Phases.lean Cost.lean" Long.lean
