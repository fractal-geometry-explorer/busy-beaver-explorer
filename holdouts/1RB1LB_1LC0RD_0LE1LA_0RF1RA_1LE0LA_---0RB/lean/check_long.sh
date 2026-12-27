#!/bin/bash
# Check the long run (FastLong.lean: 10^12 steps without a halt) with compiled code loaded; about 10 minutes.
# LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Xor.lean Trip.lean Fast.lean" FastLong.lean
