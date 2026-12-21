#!/bin/sh
export PATH=$HOME/.nix-profile/bin:$PATH
V=/tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/bb6/verify; f=$1; cd $V
thm=$(grep -oE "^Theorem (halt|nonhalt) " $f.v | awk '{print $2}' | tail -1)
cp $f.v ${f}_chk.v; printf '\nPrint Assumptions %s.\n' "$thm" >> ${f}_chk.v
t0=$(date +%s); coqc -Q . BusyCoq ${f}_chk.v > /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/cc/$f.log 2>&1; rc=$?
echo "$f thm=$thm rc=$rc secs=$(( $(date +%s)-t0 ))" >> /tmp/claude-0/-home-user/7246ba00-ad6a-534e-bba8-3f2e25653386/scratchpad/cc/results.txt
