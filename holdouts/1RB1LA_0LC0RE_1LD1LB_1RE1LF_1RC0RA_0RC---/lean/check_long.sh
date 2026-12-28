#!/bin/bash
# No halt in the first 10^6000 steps for this machine (RunLong) and for 1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA
# (SiblingLong), with compiled code loaded (tools/lean/check_native.sh). About 9 minutes each. LEAN, LEANLIB as for
# tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Run.lean Sibling.lean" RunLong.lean SiblingLong.lean
