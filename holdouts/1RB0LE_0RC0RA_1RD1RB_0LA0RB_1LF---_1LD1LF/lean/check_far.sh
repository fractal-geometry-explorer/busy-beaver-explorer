#!/bin/bash
# The run of 60 million rounds of the groups (about 2 minutes, 3 GB): FarBound.lean, with compiled code loaded.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Route.lean Transducers.lean SweepRule.lean Chain.lean Groups.lean GroupBound.lean" FarBound.lean
