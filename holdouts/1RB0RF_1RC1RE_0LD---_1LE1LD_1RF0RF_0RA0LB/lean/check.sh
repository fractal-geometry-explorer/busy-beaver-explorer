#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean); the halt itself is check_halt.sh. LEAN, LEANLIB as for tools/lean/check.sh. Route.lean
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Route.lean Feed.lean Series.lean Linear.lean
