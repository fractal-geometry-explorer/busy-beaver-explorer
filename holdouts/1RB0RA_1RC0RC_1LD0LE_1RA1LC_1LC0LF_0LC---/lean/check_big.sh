#!/bin/bash
# The long runs of the four holdouts of this table (RoundFar.lean, 97 rounds each), with compiled code loaded for
# native_decide (tools/lean/check_native.sh).  About 13 minutes, 4 GB.
set -e
cd "$(dirname "$0")"
./check.sh > /dev/null
../../../tools/lean/check_native.sh . "Machine.lean Tokens.lean Counts.lean Round.lean RoundFast.lean" RoundFar.lean
