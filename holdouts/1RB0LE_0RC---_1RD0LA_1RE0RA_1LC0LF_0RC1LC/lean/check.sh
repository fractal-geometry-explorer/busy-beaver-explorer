#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Crowd.lean Pieces.lean Table.lean RunQueue.lean TableRun.lean \
  TableRet.lean TableRunProof.lean Pass.lean MovesProof.lean Long.lean
