#!/bin/bash
# The larger bound (BoundBig.lean): 20,000 fast rounds by native_decide, about 18 minutes.  Not part of check.sh, so
# the weekly run stays short.  LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Round.lean Bound.lean BoundBig.lean
