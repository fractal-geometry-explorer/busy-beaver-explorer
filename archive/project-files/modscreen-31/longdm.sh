cd /home/user/busy-beaver-explorer/tools/hpre
for n in 1RB0LB_1LC0RE 1RB1LE_0LC0LB 1RB1RA_0RC1RC; do
python3 - $n <<'PY' >> /home/user/ms/empres_long.jsonl &
import sys, json
sys.path.insert(0,'.')
import empres
from newmodels import NEW
M=[m for m in NEW if m['name'].startswith(sys.argv[1])][0]
print(json.dumps(empres.run(M, N=300000, kmax=60, tlimit=120)), flush=True)
PY
done; wait; cp /home/user/ms/empres_long.jsonl /mnt/project-files/modscreen-31/
