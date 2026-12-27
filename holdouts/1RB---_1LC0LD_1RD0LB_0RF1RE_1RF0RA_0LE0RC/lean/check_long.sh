#!/bin/bash
# 3,000,000 rules with compiled code (Long.lean, and Long2.lean for the sister 1RB0LF_0RC1RD_0LD0RA_1RC0RE_1RF---_1LA0LB):
# no halt in the first 2^163000 steps.  About a minute each, 7 GB of memory.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Stack.lean Runs.lean Width.lean" Long.lean Long2.lean
