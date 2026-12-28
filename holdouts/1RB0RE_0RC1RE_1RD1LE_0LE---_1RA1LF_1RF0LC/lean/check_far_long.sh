#!/bin/bash
# The long runs of the three machines with this table (FarLong*.lean), with compiled code loaded
# (tools/lean/check_native.sh).  With arguments, only the files named.
set -e
cd "$(dirname "$0")"
[ $# -gt 0 ] || set -- FarLong.lean FarLongE.lean FarLongC.lean
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Macro.lean Visit.lean Kin.lean Count.lean Far.lean Total.lean WallTree.lean" "$@"
