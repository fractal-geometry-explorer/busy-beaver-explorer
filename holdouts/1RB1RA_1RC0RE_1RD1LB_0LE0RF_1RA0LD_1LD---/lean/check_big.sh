#!/bin/bash
# The long run of EndRun.lean (BoundRun.lean, 1000000 round trips), with compiled code loaded for native_decide
# (tools/lean/check_native.sh).  Written by py/endrun.py in the folder of 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Route.lean Sweep.lean Bulk.lean EndReduce.lean EndRun.lean" BoundRun.lean
