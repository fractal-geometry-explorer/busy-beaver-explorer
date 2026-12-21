#!/bin/sh
export PATH=$HOME/.nix-profile/bin:$PATH
V=/tmp/claude-0/-home-user/cc99beec-69ff-5efd-bc6c-c089c8760661/scratchpad/bb6/verify; f=$1; cd $V
thm=$(grep -oE "^Theorem (halt|nonhalt) " $f.v | awk '{print $2}' | tail -1)
cp $f.v ${f}_chk.v; printf '\nPrint Assumptions %s.\n' "$thm" >> ${f}_chk.v
t0=$(date +%s); coqc -Q . BusyCoq ${f}_chk.v > /tmp/claude-0/-home-user/cc99beec-69ff-5efd-bc6c-c089c8760661/scratchpad/cc/$f.log 2>&1; rc=$?
echo "$f thm=$thm rc=$rc secs=$(( $(date +%s)-t0 ))" >> /tmp/claude-0/-home-user/cc99beec-69ff-5efd-bc6c-c089c8760661/scratchpad/cc/results.txt
