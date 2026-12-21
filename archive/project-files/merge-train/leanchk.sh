#!/bin/bash
# usage: leanchk.sh WORKTREE NAME : Lean checks of holdouts folders touched vs origin/main
cd $1; . /etc/profile.d/lean.sh; L=/mnt/project-files/merge-train/log/$2-lean.log; : > $L
git diff --name-only origin/main.. -- holdouts | awk -F/ 'NF>2{print $2}' | sort -u | while read d; do
  if [ -x holdouts/$d/lean/check.sh ]; then holdouts/$d/lean/check.sh >/tmp/lean_$2_$d.log 2>&1 && echo "LEAN OK $d" >>$L || { echo "LEAN FAIL $d" >>$L; tail -8 /tmp/lean_$2_$d.log >>$L; }; fi
done; echo DONE >>$L
