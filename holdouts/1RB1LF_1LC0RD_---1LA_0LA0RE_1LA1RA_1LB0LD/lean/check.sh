#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Round.lean Zone.lean Reduction.lean ReductionU.lean \
  ZoneSafeCore.lean ZoneSafeStep.lean ZoneCert.lean ZoneSafe.lean OrbitFast.lean OrbitTails.lean LongKernel.lean
