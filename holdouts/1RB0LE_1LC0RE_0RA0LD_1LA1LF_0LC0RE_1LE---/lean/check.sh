#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Events.lean Visit.lean Stream.lean Cascade.lean Layers.lean Stage.lean Junction.lean TokVis.lean CWave.lean CWaveLaw.lean StageChange.lean StageTrans.lean StageReduction.lean WalkBase.lean Walk.lean StageWide.lean Narrow.lean StageZ.lean Short.lean Merged.lean EventCover.lean Push.lean Front.lean End.lean
