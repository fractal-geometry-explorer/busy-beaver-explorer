#!/bin/bash
# 8,000 rounds, more than 10^4700 steps (Far.lean), with compiled code loaded for native_decide
# (tools/lean/check_native.sh): about eight minutes.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Push.lean Front.lean" Far.lean
