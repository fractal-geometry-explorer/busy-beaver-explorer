#!/bin/bash
# The long run of LazyCalls.lean (LazyRunBig.lean, 10^5000 steps), with compiled code loaded for native_decide
# (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Tokens.lean Overflow.lean LazyCalls.lean" LazyRunBig.lean
