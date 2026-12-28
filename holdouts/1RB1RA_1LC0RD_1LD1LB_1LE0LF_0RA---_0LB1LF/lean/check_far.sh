#!/bin/bash
# No halt in the first 9.8*10^17 steps (RSimFar.lean): about 14 minutes on 4 cores, with compiled code loaded.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean RSimCut.lean" RSimFar.lean
