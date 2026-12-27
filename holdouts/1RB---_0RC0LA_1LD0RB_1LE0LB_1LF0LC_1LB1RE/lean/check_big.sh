#!/bin/bash
# The long run of P139962/EndRun.lean read in the mirror (BoundRun.lean, 1000000 round trips), with compiled code loaded
# for native_decide (tools/lean/check_native.sh).  Written by py/endrun.py in the folder of
# 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean P139962/Machine.lean P139962/Sweep.lean P139962/Bulk.lean XorMirror.lean P139962/EndReduce.lean P139962/EndRun.lean" BoundRun.lean
