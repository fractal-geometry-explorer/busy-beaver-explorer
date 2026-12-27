#!/bin/bash
# 500,000 rounds, more than 10^229000 steps (Far.lean), with compiled code loaded for native_decide
# (tools/lean/check_native.sh): about 17 minutes.  Run check.sh for the other files.
# Three modules live in another machine's folder, so everything is copied into one folder first.
set -e
cd "$(dirname "$0")"
S=../../1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF/lean
B=out/big; rm -rf $B; mkdir -p $B
cp Machine.lean Defect.lean Program17826.lean LaneRounds.lean FarLink.lean Far.lean $S/Tokens.lean $S/Total.lean $S/Program.lean $B
../../../tools/lean/check_native.sh $B "Machine.lean Tokens.lean Total.lean Defect.lean Program.lean Program17826.lean LaneRounds.lean FarLink.lean" Far.lean
