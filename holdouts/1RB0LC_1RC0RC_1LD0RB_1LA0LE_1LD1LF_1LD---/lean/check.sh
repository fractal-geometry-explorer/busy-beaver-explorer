#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
# Final.lean (the abstract visible run of 4,468,397 events, by native_decide) is checked with compiled code loaded.
set -e
cd "$(dirname "$0")"
MODS="Machine.lean Blank.lean NeedsWord.lean Pieces.lean Counter.lean Pieces2.lean Items.lean Rules.lean Step.lean FF.lean Run.lean Start.lean FastRun.lean FarRun.lean Early.lean Abs.lean AStep.lean ASound.lean ARun.lean"
../../../tools/lean/check.sh . $MODS
../../../tools/lean/check_native.sh . "$MODS" Final.lean
