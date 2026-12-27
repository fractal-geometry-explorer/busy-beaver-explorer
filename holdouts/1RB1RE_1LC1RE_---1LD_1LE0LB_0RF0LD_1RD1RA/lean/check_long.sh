#!/bin/bash
# 2.5·10^7 steps of the phase map, with compiled code (Long.lean): no halt in the first 10^330000 steps.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Seq.lean Rules.lean MapDefs.lean MapRules.lean MapTrip.lean Map.lean Width.lean" Long.lean
