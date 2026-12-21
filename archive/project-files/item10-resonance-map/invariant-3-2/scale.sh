#!/bin/bash
# usage: scale.sh K G NS  -> random rows, gaps uniform 1..G, all forms random
K=$1; G=$2; NS=$3; GRS=$(python3 -c "print(','.join(['$G']*$K))")
for part in 0 1 2 3; do GR=$GRS RND=$NS ./ss $K 1 1 400000000 $part 4 2>&1 >/dev/null | head -1 & done; wait
