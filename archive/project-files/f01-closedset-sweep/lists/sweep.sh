#!/bin/bash
# usage: sweep.sh CONFIGS BUDGET TAG [env...]   runs 4 at a time
cf=$1; bud=$2; tag=$3; shift 3
mkdir -p /root/work/sw_$tag
run1(){ m=$1; side=$2; ev=$3; shift 3
  evn=$(( $(printf '%d' "'$ev") - 65 )); mir=0; [ "$side" = R ] && mir=1
  out=/root/work/sw_$tag/${m}_${side}${ev}
  env BBM=$m BBEV=$evn BBMIRROR=$mir BBINNER=1 BBBIG=6 BBTBASE=2 BBTRACE=$((bud+300)) "$@" timeout $((bud+400)) python3 -u /root/work/tool/pclosure_list.py $out.json 5 $bud > $out.log 2>&1
  echo "$m $side$ev: $(tail -2 $out.log | tr '\n' ' ' | cut -c1-300)" >> /root/work/sw_$tag/summary.txt
}
export -f run1; export bud tag
cat $cf | xargs -P ${PAR:-4} -L 1 bash -c 'run1 $0 $1 $2 '"$*"
