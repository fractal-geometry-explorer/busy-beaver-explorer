#!/bin/bash
# The long run of this machine: no halt in 10^4000 steps (native_decide with compiled code, a few minutes), on top of check.sh.
# LEAN, LEANLIB as for tools/lean/check_native.sh (LEAN must be the binary in the toolchain's bin folder, next to leanc).
set -e
cd "$(dirname "$0")"
LEAN="$(readlink -f "$(command -v "${LEAN:-lean}")")" ../../../tools/lean/check_native.sh . \
  "Machine.lean StackMap.lean Excursion.lean LongRun.lean SizeMap.lean" LongBound.lean
