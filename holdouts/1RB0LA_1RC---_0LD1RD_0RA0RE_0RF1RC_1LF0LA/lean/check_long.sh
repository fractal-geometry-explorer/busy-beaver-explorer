#!/bin/bash
# Check the long run (CountLong.lean: 10^143 steps without a halt) with compiled code loaded; about 2 minutes.
# LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Count.lean CountRun.lean" CountLong.lean
