#!/bin/bash
# The long run (AtmLong.lean, 10^25 steps) with compiled code loaded (tools/lean/check_native.sh).  The first time also
# compiles AtmFast.lean, whose own run takes about eight minutes more.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Atm.lean AtmFast.lean AtmSteps.lean" AtmLong.lean
