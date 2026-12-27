#!/bin/bash
# The halt (HaltRun.lean): 15,932,931,653 phases by proved leaps, with compiled code loaded for native_decide
# (tools/lean/check_native.sh).  1 to 2 hours, 4 cores, about 10 GB.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Sweep.lean Phase.lean Halt.lean" HaltRun.lean
