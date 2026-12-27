#!/bin/bash
# The state of round 49,669 from blank tape (Link49669.lean) and the long run (FastLong.lean), with
# compiled code loaded (tools/lean/check_native.sh).  With arguments, only the files named.
set -e
cd "$(dirname "$0")"
[ $# -gt 0 ] || set -- Link49669.lean FastLong.lean
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Blank.lean Counter.lean Counter2.lean Model.lean Charge.lean Frame.lean OldCharge.lean Budget.lean Fast.lean FastOk.lean Data49669.lean" "$@"
