#!/bin/sh
# usage: sh check.sh /path/to/busycoq   (ccz181078/busycoq, branch BB6, tested at 1db1e73 and e4a955c, Coq 8.20.1)
# Compiles BinDblRound.v (28 round laws and the round lemma), BinDblFrozen.v (frozen-prefix round laws) and
# BinDblReach.v (blank tape reaches the frozen prefix; about 10 s), and prints their assumptions.
V=${1:?give the path of a busycoq checkout}/verify
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$V" || exit 1
[ -f Longitudinal.vo ] || make -s Longitudinal.vo 2>/dev/null || coqc -Q . BusyCoq Longitudinal.v
for f in BinDblRound BinDblFrozen BinDblReach; do cp "$HERE/$f.v" . && coqc -Q . BusyCoq $f.v || exit 1; done
printf 'From BusyCoq Require Import BinDblRound BinDblFrozen BinDblReach.\nPrint Assumptions BinDblRound.round.\nPrint Assumptions BinDblRound.P_1110.\nPrint Assumptions BinDblFrozen.frozen_round80.\nPrint Assumptions BinDblReach.reach80.\nPrint Assumptions BinDblReach.nonhalt_if_closed.\n' > BinDblRoundPA.v
coqc -Q . BusyCoq BinDblRoundPA.v
