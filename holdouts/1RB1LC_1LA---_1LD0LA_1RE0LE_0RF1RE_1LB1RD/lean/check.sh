#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Rounds.lean Sweeps.lean Wall.lean WallProof.lean

# That it never halts is proved beside the other holdout with this table (never_halts' in Never.lean); the table there
# has to be the one of Machine.lean.
OTHER=../../1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA/lean
table() { sed -n '/^def trans/,/^$/p' "$1" | grep '=>'; }
[ "$(table Machine.lean)" = "$(sed -n "/^def trans'/,/^\$/p" $OTHER/Never.lean | grep '=>')" ] || { echo "the tables differ"; exit 1; }
$OTHER/check.sh
