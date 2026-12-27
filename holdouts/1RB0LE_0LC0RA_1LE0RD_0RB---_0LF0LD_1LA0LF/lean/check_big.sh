#!/bin/bash
# 20,000 rounds, more than 10^11000 steps (Far.lean), with compiled code loaded for native_decide
# (tools/lean/check_native.sh): about 4 minutes.
set -e
cd "$(dirname "$0")"
./check.sh > /dev/null
../../../tools/lean/check_native.sh . "Tokens.lean Total.lean Program.lean" Far.lean
