#!/bin/sh
# Build the busycoq proof that 1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC never halts (bbchallenge 157488).
# usage: sh build.sh /path/to/busycoq
#   (a checkout of https://github.com/ccz181078/busycoq on the BB6 branch, tested at e4a955c)
# The proof is busycoq pull request 146's file (Alex Havrilla, commit 962556a) for the twin
# 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD with twin146.patch applied: the twin's table, step lemmas and
# stepping tactic, and the right-facing configuration split into states E and C. Coq 8.20.1, about 2.5 minutes.
set -e
BC=${1:?give the path of a busycoq checkout (BB6 branch)}
HERE=$(cd "$(dirname "$0")" && pwd)
V="$BC/verify"
cd "$BC"
git cat-file -e 962556a 2>/dev/null || git fetch -q https://github.com/ccz181078/busycoq refs/pull/146/head
git show 962556a:verify/M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RD.v > "$V"/M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RD.v
cp "$V"/M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RD.v "$V"/M_1RB1LD_1RC1RF_1LA1RD_1RE0LB_HHH0RA_0LA1RC.v
patch -s "$V"/M_1RB1LD_1RC1RF_1LA1RD_1RE0LB_HHH0RA_0LA1RC.v "$HERE"/twin146.patch
cd "$V"
[ -f Makefile.coq ] || make Makefile.coq > /dev/null
make -f Makefile.coq Individual62.vo > /dev/null 2>&1
t0=$(date +%s)
coqc -Q . BusyCoq M_1RB1LD_1RC1RF_1LA1RD_1RE0LB_HHH0RA_0LA1RC.v
printf 'From BusyCoq Require Import Individual62 M_1RB1LD_1RC1RF_1LA1RD_1RE0LB_HHH0RA_0LA1RC.\nPrint Assumptions M_1RB1LD_1RC1RF_1LA1RD_1RE0LB_HHH0RA_0LA1RC.nonhalt.\nCheck M_1RB1LD_1RC1RF_1LA1RD_1RE0LB_HHH0RA_0LA1RC.nonhalt.\n' > PA157488.v
coqc -Q . BusyCoq PA157488.v
echo "compiled in $(( $(date +%s) - t0 )) s"
