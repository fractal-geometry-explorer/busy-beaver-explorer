#!/bin/sh
# usage: sh check_chain.sh /path/to/busycoq [ROUNDS]   (after check_parametric.sh; Coq 8.18.0)
# Builds Chain.v (the round checker and its soundness), writes ChainCerts.v with emit_chain.py (default 1500 rounds)
# and checks it: about 4 minutes for 1500 rounds. Expect "Closed under the global context" for good_reach and reaches.
B=${1:?give the path of a busycoq checkout}
R=${2:-1500}
V=$B/verify
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$V"
cp "$HERE/Chain.v" .
coqc -Q . BusyCoq -Q ./BigInt BigInt Chain.v 2>&1 | grep -E "Closed|Axioms|rror" || true
python3 "$HERE/emit_chain.py" "$R" > ChainCerts.v
grep "cells of the final packet" ChainCerts.v | sed 's/: [0-9]*;/:/'
coqc -Q . BusyCoq -Q ./BigInt BigInt ChainCerts.v 2>&1 | grep -E "Closed|Axioms|rror" || true
