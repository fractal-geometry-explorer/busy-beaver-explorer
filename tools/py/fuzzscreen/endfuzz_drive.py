# endfuzz_drive.py OUT TRIALS W TC: run tools/c/endfuzz.c (path in EF) with TMPL=near on every machine of
# endfuzz_machines.txt, 4 in parallel, one write-once JSON per machine in OUT.
import sys, os, subprocess
from multiprocessing import Pool
out, T, W, TC = sys.argv[1:5]
ms = [m for m in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'endfuzz_machines.txt')).read().split() if not os.path.exists(os.path.join(out, m + '.json'))]
def go(m):
    r = subprocess.run([os.environ.get('EF', 'endfuzz'), m, T, '7', W, TC], capture_output=True, text=True, env=dict(os.environ, TMPL='near'))
    open('/tmp/e_' + m, 'w').write(r.stdout)
    subprocess.run(['cp', '/tmp/e_' + m, os.path.join(out, m + '.json')])
    return m
with Pool(4) as p:
    for i, m in enumerate(p.imap_unordered(go, ms)): print(i, m, flush=True)
