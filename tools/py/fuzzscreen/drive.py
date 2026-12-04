# drive.py OUTDIR W TRIALS LIST: run fuzzscreen on every machine of LIST not yet done (one write-once file per machine)
# FZ: path of the compiled tools/c/fuzzscreen.c (gcc -O2 -march=native -o fuzzscreen fuzzscreen.c)
import sys, os, subprocess
from multiprocessing import Pool
out, W, T, lst = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
ms = [l.strip() for l in open(lst) if l.strip()]
todo = [m for m in ms if not os.path.exists(os.path.join(out, m + '.json'))]
def go(m):
    r = subprocess.run([os.environ.get('FZ', 'fuzzscreen'), m, T, '1', W], capture_output=True, text=True, timeout=3000)
    tmp = os.path.join('/tmp', m + '.json')
    open(tmp, 'w').write(r.stdout)
    os.system('cp %s %s' % (tmp, os.path.join(out, m + '.json')))
    return m
with Pool(4) as p:
    for i, m in enumerate(p.imap_unordered(go, todo)):
        print(i, m, flush=True)
