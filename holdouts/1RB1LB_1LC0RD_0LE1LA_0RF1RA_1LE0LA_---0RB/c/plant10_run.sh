#!/bin/bash
K=$1; F=$2; N=$((K + (K>20000?K:20000)))
out=$(QUIET=1 INJK=$K INJF=$F ./plant10 $N 0 100000000 | grep -E '^(INJ|HALT|LASTISO|END|NOPLACE)' | tr '\n' ' ')
echo "K=$K F=$F $out"
