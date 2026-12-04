# confirm.py SRC_DIR OUT_DIR W TRIALS: re-test every lattice / blocklang signal of SRC_DIR with more trials at width W,
# FZ: path of the compiled tools/c/fuzzscreen.c (gcc -O2 -march=native -o fuzzscreen fuzzscreen.c)
# with density-matched off-lattice controls (ctlQ). One write-once file per machine in OUT_DIR.
import sys, os, subprocess, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from analyze import load, rate
from multiprocessing import Pool
src, out, W, T = sys.argv[1:5]
R = load(src); jobs = []
for m, r in sorted(R.items()):
    if 'fam' not in r: continue
    F = r['fam']; fams = set()
    l1 = rate(F, 'lat1')
    if l1 and l1 >= 0.1:
        for Q in range(2, 7):
            if rate(F, 'lat%d' % Q) == 0: fams |= {5 + Q, 11 + Q}
        if fams: fams.add(6)
    u = rate(F, 'unif')
    if u and u >= 0.3 and (rate(F, 'iid') == 0 or rate(F, 'markov') == 0) and any(s['p'] >= 2 for s in r['segs']):
        fams |= {3, 4, 5}
    if fams and not os.path.exists(os.path.join(out, m + '.json')):
        jobs.append((m, ','.join(map(str, sorted(fams)))))
print(len(jobs), 'jobs', flush=True)
def go(j):
    m, f = j
    r = subprocess.run([os.environ.get('FZ', 'fuzzscreen'), m, T, '7', W], capture_output=True, text=True, env=dict(os.environ, FAMS=f))
    open('/tmp/c_' + m, 'w').write(r.stdout)
    subprocess.run(['cp', '/tmp/c_' + m, os.path.join(out, m + '.json')])
    return m
with Pool(4) as p:
    for i, m in enumerate(p.imap_unordered(go, jobs)): print(i, m, flush=True)
