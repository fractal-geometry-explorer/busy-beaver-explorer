#!/bin/bash
# The long run of MovesRun.lean: no halt in 10^23 steps (about 16 minutes).  LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Moves.lean MovesRun.lean" MovesRunBig.lean
