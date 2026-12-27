#!/bin/bash
# The long run of Binary.lean: no halt in 2^100000 steps.  LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Tokens.lean Jumps.lean Binary.lean BinaryRunBig.lean
