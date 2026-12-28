#!/bin/bash
# No halt in the first 10^250000 steps for the three holdouts with this table (FarLongA, FarLongE, FarLongD), with compiled
# code loaded (tools/lean/check_native.sh). About 2 minutes each. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Events.lean Walk.lean Halt.lean Far.lean" \
  FarLongA.lean FarLongE.lean FarLongD.lean
