#!/bin/sh
# Build the busycoq proof that 1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB never halts (bbchallenge 110862).
# usage: sh build.sh /path/to/busycoq
#   (a checkout of https://github.com/ccz181078/busycoq on the BB6 branch, tested at e4a955c)
# M_1RB1RF_1LC1RD_1RA1LD_1RE0LA_HHH0RC_0LC1RB.v is a short file on top of the twin port (../../1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC/coq); that proof is compiled first.
# Coq 8.20.1, about 2.5 + 1 minutes.
set -e
BC=${1:?give the path of a busycoq checkout (BB6 branch)}
HERE=$(cd "$(dirname "$0")" && pwd)
V="$BC/verify"
sh "$HERE"/../../1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC/coq/build.sh "$BC"
cp "$HERE"/M_1RB1RF_1LC1RD_1RA1LD_1RE0LA_HHH0RC_0LC1RB.v "$V"/
cd "$V"
t0=$(date +%s)
coqc -Q . BusyCoq M_1RB1RF_1LC1RD_1RA1LD_1RE0LA_HHH0RC_0LC1RB.v
M=$(basename M_1RB1RF_1LC1RD_1RA1LD_1RE0LA_HHH0RC_0LC1RB.v .v)
printf "From BusyCoq Require Import Individual62 $M.\nPrint Assumptions $M.nonhalt.\nCheck $M.nonhalt.\n" > PA110862.v
coqc -Q . BusyCoq PA110862.v
echo "compiled in $(( $(date +%s) - t0 )) s"
