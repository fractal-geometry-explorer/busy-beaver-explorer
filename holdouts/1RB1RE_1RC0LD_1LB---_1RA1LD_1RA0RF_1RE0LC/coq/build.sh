#!/bin/sh
# usage: sh build.sh /path/to/busycoq     (a checkout of the BB6 branch of ccz181078/busycoq, tested at 9400a31)
# Coq 8.20.1, 19 minutes; nearly all of it is the evaluation in the theorem nonhalt.
set -e
BC=${1:?give the path of a busycoq checkout (BB6 branch)}
HERE=$(cd "$(dirname "$0")" && pwd)
cp "$HERE"/Repeat151599.v "$BC/verify"/
cd "$BC/verify"
[ -f Makefile.coq ] || make Makefile.coq > /dev/null
make -f Makefile.coq ES_v3.vo Individual62.vo > /dev/null 2>&1
coqc -Q . BusyCoq -Q ./BigInt BigInt Repeat151599.v
