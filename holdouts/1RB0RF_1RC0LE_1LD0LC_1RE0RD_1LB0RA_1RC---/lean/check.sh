#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh. Route.lean
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Halt.lean Route.lean Zone.lean Opening.lean Walls.lean Gates.lean Fork.lean Both.lean Source.lean Gaps.lean Period.lean Flip.lean Copy.lean Meet.lean Signal.lean
