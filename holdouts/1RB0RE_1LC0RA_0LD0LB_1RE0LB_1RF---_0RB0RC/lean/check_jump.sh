#!/bin/bash
# No halt in the first 10^50,000,000 steps for the three holdouts with this table: the proved walk, many rounds at once, with compiled
# code loaded (tools/lean/check_native.sh). About 6 minutes each. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Events.lean Walk.lean Halt.lean Far.lean Jump.lean" \
  JumpA.lean JumpE.lean JumpD.lean
