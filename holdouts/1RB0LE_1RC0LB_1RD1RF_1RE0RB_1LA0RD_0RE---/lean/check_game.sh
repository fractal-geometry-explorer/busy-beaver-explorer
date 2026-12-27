#!/bin/bash
# Check the long runs with compiled code (about 4 minutes). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . \
  "Machine.lean Gadgets.lean Macro.lean Events.lean Sweeps.lean Game.lean HaltNeeds.lean Partners.lean" \
  GameRunBig.lean PartnersRun.lean
