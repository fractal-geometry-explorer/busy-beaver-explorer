#!/bin/bash
# The long runs (LongBound.lean and LongTwin.lean, native_decide) with compiled code loaded: tools/lean/check_native.sh.
# About 20 minutes and 2 GB each.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Pieces.lean Table.lean RunQueue.lean TableRun.lean \
  TableRet.lean TableRunProof.lean Pass.lean MovesProof.lean Long.lean" ${@:-LongBound.lean LongTwin.lean}
