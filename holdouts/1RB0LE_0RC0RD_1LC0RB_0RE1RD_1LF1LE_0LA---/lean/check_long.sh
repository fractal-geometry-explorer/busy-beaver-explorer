#!/bin/bash
# The long run of the cascade map with exact step counts (Long.lean, 6.1·10^26 steps), with compiled code loaded for
# native_decide (tools/lean/check_native.sh). About 11 minutes.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Cascade.lean Cost.lean" Long.lean
