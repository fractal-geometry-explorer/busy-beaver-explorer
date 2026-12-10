#!/bin/sh
# Build the busycoq proof that 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD never halts (bbchallenge 44531).
# usage: sh build.sh /path/to/busycoq
#   (a checkout of https://github.com/ccz181078/busycoq on the BB6 branch, tested at e4a955c)
# M_1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_HHH1RD.v is a short file on top of busycoq pull request 146 (M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RD.v, commit 962556a); that proof is compiled first.
# Coq 8.20.1, about 2.5 + 1 minutes.
set -e
BC=${1:?give the path of a busycoq checkout (BB6 branch)}
HERE=$(cd "$(dirname "$0")" && pwd)
V="$BC/verify"
cd "$BC"; git cat-file -e 962556a 2>/dev/null || git fetch -q https://github.com/ccz181078/busycoq refs/pull/146/head
git show 962556a:verify/M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RD.v > "$V"/M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RD.v
cd "$V"; [ -f Makefile.coq ] || make Makefile.coq > /dev/null; make -f Makefile.coq Individual62.vo > /dev/null 2>&1
coqc -Q . BusyCoq M_1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_HHH1RD.v
cp "$HERE"/M_1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_HHH1RD.v "$V"/
cd "$V"
t0=$(date +%s)
coqc -Q . BusyCoq M_1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_HHH1RD.v
M=$(basename M_1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_HHH1RD.v .v)
printf "From BusyCoq Require Import Individual62 $M.\nPrint Assumptions $M.nonhalt.\nCheck $M.nonhalt.\n" > PA44531.v
coqc -Q . BusyCoq PA44531.v
echo "compiled in $(( $(date +%s) - t0 )) s"
