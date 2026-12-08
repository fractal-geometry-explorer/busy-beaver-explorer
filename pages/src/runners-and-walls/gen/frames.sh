#!/bin/bash
# dump per-cycle frames around each frozen "2 0" emission (near miss) of the three runs
mkdir -p /tmp/rw/frames; cd /tmp/rw
for s in A F D; do case $s in A) st=0;; F) st=5;; D) st=3;; esac
 L=/mnt/project-files/item18-resonance/emissions_start${s}_1e11.txt.gz
 zcat $L | awk '$5==2 && $6==0 {print NR}' | while read n; do
   read c0 s0 <<<$(zcat $L | sed -n "$((n-3))p" | awk '{print $1,$2}')
   read c1 s1 <<<$(zcat $L | sed -n "$((n+2))p" | awk '{print $1,$2}')
   cn=$(zcat $L | sed -n "${n}p" | awk '{print $1}')
   out=frames/${s}_$cn.txt; [ -s $out ] && continue
   rm -rf /tmp/ck_$s; LR_CKPT=/tmp/ck_$s PMC_FRAMES=$out PMC_FRAME_FROM=$s0 PMC_FRAME_MAX=$((c1-c0+40)) /tmp/pmc $st 1e12 >/dev/null
   echo "$s $cn from $c0 to $c1: $(wc -l <$out) frames"
 done; done
