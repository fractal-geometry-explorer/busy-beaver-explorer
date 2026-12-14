#!/bin/sh
# usage: sh check.sh /path/to/busycoq   (ccz181078/busycoq, branch BB6, tested at 1db1e73 with Coq 8.20.1)
# Builds G13Rules.v (a few seconds once ES_v3 is built). Expect "Closed under the global context" six times.
V=${1:?give the path of a busycoq checkout}/verify
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$V"
for f in ES_v2 ES_v3 Individual62; do [ -f $f.vo ] || make -s $f.vo 2>/dev/null || coqc -Q . BusyCoq $f.v; done
cp "$HERE/G13Rules.v" .
coqc -Q . BusyCoq G13Rules.v | grep -v "Tactic call"
