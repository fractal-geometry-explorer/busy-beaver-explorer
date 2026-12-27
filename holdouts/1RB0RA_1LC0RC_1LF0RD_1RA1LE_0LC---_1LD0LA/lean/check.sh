#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean HaltExample.lean Cycle64.lean Return.lean Cycle64Glue.lean ReturnData.lean Forever.lean FromBlank.lean
