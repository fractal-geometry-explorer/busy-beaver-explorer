#!/bin/sh
# usage: run1.sh M_xxx  (file in bb6/verify)
export PATH=/nix/store/s1bggrgcawgmhx3arpa9aqjara3720di-coq-8.20.1/bin:$PATH
V=/tmp/claude-0/bb6/verify; f=$1; cd $V
thm=$(grep -oE "^Theorem (halt|nonhalt) " $f.v | awk '{print $2}' | tail -1)
cp $f.v ${f}_chk.v; printf '\nPrint Assumptions %s.\n' "$thm" >> ${f}_chk.v
t0=$(date +%s); coqc -Q . BusyCoq ${f}_chk.v > /tmp/claude-0/cc/$f.log 2>&1; rc=$?
echo "$f thm=$thm rc=$rc secs=$(( $(date +%s)-t0 ))" >> /tmp/claude-0/cc/results.txt
