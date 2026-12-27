#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean); about a minute. LEAN, LEANLIB as for
# tools/lean/check.sh.  The long runs are in check_game.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Gadgets.lean Macro.lean Events.lean Sweeps.lean FourOnes.lean \
  Game.lean HaltNeeds.lean Partners.lean GameRun.lean
