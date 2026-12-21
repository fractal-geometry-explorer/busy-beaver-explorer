"""longrun job: cjk sweep of one shard of BB6_holdouts_608.txt. args: SHARD NSHARD K SEC"""
import sys, time, json
import longrun
from sweep_cjk import one
sh, nsh, K, sec = map(int, sys.argv[1:5])
ms = [l.split()[-1] for l in open('BB6_holdouts_608.txt') if l.strip()][sh::nsh]
st = longrun.load(default={'done': {}})
last = time.time()
for m in ms:
    if m in st['done']: continue
    st['done'][m] = one((m, K, sec))
    if time.time() - last > 120:
        longrun.save(st, progress='%d/%d certs=%d' % (len(st['done']), len(ms), sum(isinstance(r['cert'], dict) for r in st['done'].values())))
        last = time.time()
longrun.save(st, progress='done %d/%d certs=%d' % (len(st['done']), len(ms), sum(isinstance(r['cert'], dict) for r in st['done'].values())))
