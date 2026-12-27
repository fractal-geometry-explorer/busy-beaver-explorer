#!/bin/bash
# Check LongRun.lean (no halt in the first 10^939129 steps; the next stock) and WholeRun.lean (the whole chain of stocks, no halt in the first
# 10^1436813 steps) with compiled code loaded: about 9 minutes. Each runs the checked simulator from blank tape once (75 seconds).
# LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
python3 nested_rules.py > Moves.lean
python3 deep_rules.py > DeepMoves.lean
../../../tools/lean/check_native.sh . "Machine.lean Counter.lean Induct.lean Second.lean Moves.lean Nested.lean DeepMoves.lean Fast.lean Deep.lean Checkpoint.lean EndOfStock.lean WholeStock.lean EndAll.lean AnyStock.lean SecondStock.lean Chain.lean FromBlank.lean Parity.lean Inside.lean Front.lean Edge.lean Return.lean Collapses.lean Survive.lean" LongRun.lean WholeRun.lean
