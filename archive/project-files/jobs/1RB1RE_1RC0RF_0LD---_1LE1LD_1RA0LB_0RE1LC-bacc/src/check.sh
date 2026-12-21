#!/bin/bash
# --verify: the restored checkpoint is a well-formed bacc checkpoint (header, 0/1 tape, step count)
C=$LR_CKPT; f=$C/ck6.txt
[ -s $f ] || exit 1
head -1 $f | grep -Eq '^0 [0-9]+ [A-F]$' || exit 1
sed -n 3p $f | grep -Eq '^[0-9]+$' || exit 1
sed -n 2p $f | tr -d '01\n' | wc -c | grep -qx 0 || exit 1
h=$(head -1 $f | cut -d' ' -f2); n=$(sed -n 2p $f | tr -d '\n' | wc -c); [ $h -lt $n ] || exit 1
