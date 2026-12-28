#!/bin/bash
# No halt in the first 10^5000 steps (MemoLong.lean), with compiled code loaded (tools/lean/check_native.sh). About 12
# minutes. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Blocks.lean MemoRun.lean" MemoLong.lean
