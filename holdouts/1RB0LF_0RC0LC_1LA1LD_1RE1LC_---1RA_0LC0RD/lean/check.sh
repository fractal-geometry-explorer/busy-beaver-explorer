#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Walls.lean Pass.lean Classes.lean Reach.lean Sibling.lean Jump.lean Groups.lean Births.lean LeftEnd.lean
# JumpRun.lean (10^100 steps, native_decide, about 8 minutes) needs compiled code; from the top folder:
# tools/lean/check_native.sh holdouts/1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD/lean "Machine.lean Blank.lean Rules.lean Walls.lean Pass.lean Reach.lean Sibling.lean Jump.lean" JumpRun.lean
