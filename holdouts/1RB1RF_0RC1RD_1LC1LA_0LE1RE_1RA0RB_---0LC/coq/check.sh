#!/bin/bash
# Rebuild Eric Marion's proof (github.com/emmarion/bb6-175438) from source and derive our own statement from it.
# Needs Coq 8.20.1, about 12 CPU hours and 12 GB of memory.   usage: check.sh [work-dir] [jobs]
set -e
HERE=$(cd "$(dirname "$0")" && pwd); W=${1:-/tmp/bb6-175438}; J=${2:-4}; M=M_1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_HHH0LC
[ -d "$W/r" ] || git clone -q https://github.com/emmarion/bb6-175438 "$W/r"
git -C "$W/r" checkout -q 0aedd0ad712a4d4199231431c73f6c6491c15952
D=$W/r/verify/$M; ulimit -s 65520
make -C "$D" -j"$J"                      # ends with their statement file: "Closed under the global context"
mkdir -p "$W/chk"; cp "$HERE/Own.v" "$HERE/OwnFinal.v" "$W/chk/"
Q=(-w none -Q "$W/r/verify" BusyCoq); for x in e000_399 e400_up other x y; do Q+=(-Q "$D/$x" L3); done; Q+=(-Q "$W/chk" Chk)
coqc "${Q[@]}" "$W/chk/Own.v"; coqc "${Q[@]}" "$W/chk/OwnFinal.v"
echo ALL CHECKED
