cd ~/ps
cat todo.txt | xargs -P4 -I{} sh -c 'grep -q VERIFY w_{}.log 2>/dev/null || timeout 300 python3 vnest2.py {} 1e8 4 > w_{}.log 2>&1'
cat ps66.txt | xargs -P4 -I{} sh -c 'grep -q END d_{}.log 2>/dev/null || timeout 120 python3 runn.py {} 90 > d_{}.log 2>&1'
cp w_*.log d_*.log v_*.log /mnt/project-files/pairstack-nest/logs/ 2>/dev/null
echo SWEEPDONE
