#!/bin/bash
# No halt in the first 10^18 steps (FarLong.lean), with compiled code loaded for native_decide
# (tools/lean/check_native.sh). About half an hour; not part of check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean FarRun.lean" FarLong.lean
