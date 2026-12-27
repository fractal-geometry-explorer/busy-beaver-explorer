#!/bin/bash
# Check the long run (FuelLong.lean: 10^7000 steps without a halt) with compiled code loaded; about 3 minutes.
# LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Macro.lean HaltIff.lean JumpIff.lean FuelRun.lean" FuelLong.lean
