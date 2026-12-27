#!/bin/bash
# 8·10^9 steps of the halving map with step counts, with compiled code (Long.lean): no halt in the first 5·10^26 steps.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean BPieces.lean Blocks.lean RulesH.lean Halving.lean Cost.lean" Long.lean
