#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Trip.lean Reach.lean CursorRules.lean Cursor.lean FrontierRules.lean Frontier.lean Core.lean CoreSeps.lean StallHalt.lean
