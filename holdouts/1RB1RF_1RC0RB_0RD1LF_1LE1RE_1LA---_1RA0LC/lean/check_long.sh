#!/bin/bash
# Check lean/LongBound.lean (10^27 steps; about 7 minutes) with the program of lean/GoRun.lean compiled. LEAN, LEANLIB as for
# tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Chain.lean EndRules.lean Ends.lean UsedUp.lean RightUp.lean Carry.lean GoRules.lean GoRun.lean GoProof.lean" LongBound.lean
