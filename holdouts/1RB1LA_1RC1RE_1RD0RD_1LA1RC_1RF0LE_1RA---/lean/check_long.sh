#!/bin/bash
# Check LongRun.lean (no halt in the first 10^939129 steps; the next stock) with compiled code loaded: about 3 minutes, 75 seconds of it one run
# of the checked simulator. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
python3 nested_rules.py > Moves.lean
python3 deep_rules.py > DeepMoves.lean
../../../tools/lean/check_native.sh . "Machine.lean Counter.lean Induct.lean Second.lean Moves.lean Nested.lean DeepMoves.lean Fast.lean Deep.lean Checkpoint.lean EndOfStock.lean WholeStock.lean EndAll.lean AnyStock.lean SecondStock.lean" LongRun.lean
