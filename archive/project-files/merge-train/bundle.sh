#!/bin/bash
# usage: bundle.sh NAME patch1 patch2 ...   (builds /home/user/NAME from origin/main, applies, tests)
set -u
N=$1; shift
R=/home/user/busy-beaver-explorer; W=/home/user/$N; L=/mnt/project-files/merge-train/log/$N.log
IN=/mnt/project-files/merge-train/incoming
cd $R; git worktree remove --force $W 2>/dev/null; git worktree add -q -B mt-$N $W origin/main || exit 1; cd $W || exit 1
. /etc/profile.d/lean.sh
: > $L
for p in "$@"; do
  if git am -3 -q $IN/$p.patch >/tmp/am_$N.log 2>&1; then echo "APPLY OK $p" >>$L; else echo "APPLY FAIL $p" >>$L; tail -5 /tmp/am_$N.log >>$L; git am --abort; fi
done
python3 holdouts/build_pages.py >/dev/null 2>&1
[ -f holdouts/negative_results/build.py ] && python3 holdouts/negative_results/build.py >/dev/null 2>&1
echo "DIRTY AFTER REBUILD:" >>$L; git status --short >>$L
python3 holdouts/test_holdouts.py >/tmp/th_$N.log 2>&1 && echo "TEST_HOLDOUTS OK" >>$L || { echo "TEST_HOLDOUTS FAIL" >>$L; tail -20 /tmp/th_$N.log >>$L; }
git diff --name-only origin/main.. | while read f; do s=$(stat -c %s "$f" 2>/dev/null || echo 0); [ "$s" -gt 900000 ] && echo "BIG $s $f" >>$L; done
git diff --name-only origin/main.. -- holdouts | awk -F/ 'NF>2{print $2}' | sort -u | while read d; do
  if [ -x holdouts/$d/lean/check.sh ]; then holdouts/$d/lean/check.sh >/tmp/lean_${N}_$d.log 2>&1 && echo "LEAN OK $d" >>$L || { echo "LEAN FAIL $d" >>$L; tail -8 /tmp/lean_${N}_$d.log >>$L; }; fi
done
echo DONE >>$L
