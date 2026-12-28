#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
# Zone.lean (2 MB, 32 theorems) is not kept in the repository: it is written here by its generator.
python3 zone_rules.py > Zone.lean
# Moves.lean (2 MB) is written the same way.
python3 nested_rules.py > Moves.lean
python3 regular_rules.py > RegMoves.lean
python3 collapse_rules.py > ColMoves.lean
python3 gap_rules.py > GapMoves.lean
python3 deep_rules.py > DeepMoves.lean
../../../tools/lean/check.sh . Machine.lean Parity.lean Inside.lean Front.lean Edge.lean Return.lean Collapses.lean Blank.lean Rules.lean Counter.lean Induct.lean Second.lean Zone.lean Moves.lean Nested.lean RegMoves.lean Regular.lean ColMoves.lean Collapse.lean GapMoves.lean Gap.lean AnyRow.lean DeepMoves.lean Fast.lean Deep.lean Checkpoint.lean EndOfStock.lean WholeStock.lean EndAll.lean AnyStock.lean SecondStock.lean Chain.lean FromBlank.lean Survive.lean GapStock.lean Copies.lean GapCopies.lean AnyGap.lean GapPlaces.lean Behind.lean StockLife.lean RightEnds.lean Shield.lean Touch.lean Steady.lean Pieces.lean PieceRuns.lean Pattern.lean LastStocks.lean LongString.lean LongStrings.lean Erased.lean ErasedRuns.lean Grown.lean GrownRuns.lean GrownMore.lean GrownTwice.lean GrownEnds.lean GrownLevels.lean GrownAns.lean GrownRow.lean
# LongRun.lean and WholeRun.lean (long evaluations) need compiled code: check_long.sh
# GrownMoreRuns.lean, GrownTwiceRuns.lean and GrownBetweenRuns.lean (106 certificates), GrownFirstRuns.lean, GrownNodes.lean (131 kinds of levels), GrownAnswers.lean, GrownRowCells.lean, GrownCounter.lean, GrownErasedCells.lean, GrownErased.lean, GrownUsedCells.lean and GrownUsed.lean take longer: check_more.sh
