import sys, json, time
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/hpre')
import empres
from allmodels import MODELS
name, T, m, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
M = [x for x in MODELS if x['name'].startswith(name)][0]
r = empres.run(M, mods=(m,), Ts=(T,), N=N, kmax=int(sys.argv[5]) if len(sys.argv)>5 else 40, tlimit=int(sys.argv[6]) if len(sys.argv)>6 else 40)
print(json.dumps(r))
