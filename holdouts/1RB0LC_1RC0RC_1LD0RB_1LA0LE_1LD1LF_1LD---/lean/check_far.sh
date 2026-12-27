#!/bin/bash
# The long runs of FarRunA.lean and FarRunD.lean with compiled code loaded, one after the other (about 15 minutes; not
# in check.sh). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
[ $# = 0 ] && set -- FarRunA.lean FarRunD.lean
../../../tools/lean/check_native.sh . "Machine.lean Pieces.lean Counter.lean Pieces2.lean Items.lean Rules.lean Step.lean FF.lean Run.lean Start.lean FastRun.lean FarRun.lean" "$@"
