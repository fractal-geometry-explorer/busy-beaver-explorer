#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
# Init.lean stays last: its .olean has the name of Lean's own Init, and a file compiled after it would import it.
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Counter.lean Cascade.lean RoundMap.lean RoundMapCheck.lean Queue.lean Init.lean
