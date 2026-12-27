#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean VisitL.lean VisitR.lean Counter.lean Stream.lean Visit.lean Layers.lean Stage.lean Junction.lean StageReduction.lean CWave.lean CWaveLaw.lean Absorb.lean WalkBase.lean Walk.lean StageWide.lean Narrow.lean StageZ.lean Short.lean Push.lean Front.lean End.lean
