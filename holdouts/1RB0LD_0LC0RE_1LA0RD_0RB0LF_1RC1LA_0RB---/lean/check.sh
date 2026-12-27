#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean VisitL.lean VisitR.lean Counter.lean Stream.lean MMachine.lean MVisit.lean MLayers.lean MStage.lean MirrorStage.lean StageReduction.lean MWave.lean MCross.lean MReturn.lean MTail.lean MCell.lean MSweep.lean MRound.lean Push.lean Front.lean End.lean
