# one.py MACHINE : refined block-window FAR grid for one machine; prints "result NONHALT" on a closure
import sys, os, subprocess, itertools, time
m = sys.argv[1]; EXE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'blkfar2')
WMAX = int(os.environ.get('WMAXR', '6')); budget = float(os.environ.get('BUDGET', '1e9')); t0 = time.time()
PARAMS = [(2,1,2),(3,1,3),(1,2,3),(2,2,3),(1,3,3),(2,3,3),(1,4,3),(2,4,3),(1,6,3)]
SUMS = [(1,1),(2,1),(3,1),(4,1),(3,2),(4,2),(2,0),(3,0)]   # SUMB=0: last digit only... kept as acc = n mod m
for mir, d, (kd, md, ks), mask, (sm, sb) in itertools.product((0,1),(0,1),PARAMS,(0,1),SUMS):
    if md % sm and sm > 1: continue
    for w in range(1, WMAX + 1):
        if time.time() - t0 > budget: print('result UNKNOWN budget'); sys.exit(0)
        env = dict(os.environ, WIN=str(w), MASK=str(mask), SUMM=str(sm), SUMB=str(sb))
        o = subprocess.run([EXE, m, str(mir), str(d), str(kd), str(md), str(ks), '0', '1000000', '1'], capture_output=True, text=True, env=env).stdout.strip()
        if o.startswith('CLOSED'): print(o); print('result NONHALT'); sys.exit(0)
        if not o.startswith('NOTFOUND'): break
print('result UNKNOWN')
