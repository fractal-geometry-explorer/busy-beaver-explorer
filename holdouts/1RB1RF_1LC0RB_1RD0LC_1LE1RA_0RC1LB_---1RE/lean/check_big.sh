#!/bin/bash
# The larger bound (BoundBig.lean): 1,000,000 rounds by native_decide with compiled code loaded, about 10 minutes.
# Not part of check.sh, so the weekly run stays short.  LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Round.lean FastRound.lean" BoundBig.lean
