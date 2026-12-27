#!/bin/bash
# The long run of Calls.lean: no halt in 10^300 steps.  LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . D1Variants.lean Overflow.lean Calls.lean CallsRunBig.lean
