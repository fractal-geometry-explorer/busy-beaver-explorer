cd /home/user/bbe/holdouts/1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RA---/lean
. /etc/profile.d/lean.sh; export LEAN_PATH="$LEANLIB:$(pwd)/out:$(pwd)/../../../tools/lean/out"
L=/mnt/project-files/leads-50-20261207/item07-cascades/1ra/logs; mkdir -p $L
for f in "$@"; do b=$(basename $f .lean); ( s0=$(date +%s); timeout 2400 $LEAN -o out/$b.olean $f > $L/$b.log 2>&1; echo "exit $? time $(( $(date +%s) - s0 ))" >> $L/$b.log ) ; done
