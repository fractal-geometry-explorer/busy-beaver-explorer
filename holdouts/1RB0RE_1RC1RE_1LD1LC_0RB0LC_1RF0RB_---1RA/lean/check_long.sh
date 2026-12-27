#!/bin/bash
# Check the long run (FastLong.lean: 2*10^12 steps without a halt) with compiled code loaded; about 13 minutes.
# LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean BitModel.lean Fast.lean" FastLong.lean
