#!/bin/bash
# build $1.vo and its deps
build(){ local f=$1; [ -f $f.vo ] && return 0; local deps=$(coqdep -Q . BusyCoq -Q ./BigInt BigInt $f.v 2>/dev/null | head -1 | sed 's/.*required_vo: [^ ]*\.v//'); for d in $deps; do d=${d#./}; build ${d%.vo} || return 1; done; echo "coqc $f" >&2; coqc -Q . BusyCoq -Q ./BigInt BigInt $f.v || { echo FAIL $f >&2; return 1; }; }
build $1
