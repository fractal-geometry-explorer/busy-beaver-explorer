import sys, json, os
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/hpre')
from absfix import screen
from allmodels import MODELS
from newmodels import NEW
name, T, Mod, dr, tl = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5])
M = [m for m in MODELS + NEW if m['name'].startswith(name)][0]
r = screen(M, lambda mo, i: (T, Mod), tlimit=tl, piece_cap=20000, kmax=5000, direction=dr)
r.pop('set', None) if r['res'] != 'CLOSED' else None
r.update(name=M['name'], spec=[dr, T, Mod, -1], tl=tl)
print(json.dumps(r)); open('/home/user/ms/deep.jsonl', 'a').write(json.dumps(r) + '\n')
