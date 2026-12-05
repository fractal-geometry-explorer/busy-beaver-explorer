# confirm.py SCREEN_DIR OUT TRIALS W TC: rerun the sides that showed any halt in the screen, with more trials,
# a later template (width W) and a longer word collection (TC steps); families obs, mut1, mk, mkp, unif.
import sys, os, json, glob, subprocess
from multiprocessing import Pool
src, out, T, W, TC = sys.argv[1:6]
jobs = []
for f in sorted(glob.glob(os.path.join(src, '*.json'))):
    r = json.load(open(f)); sides = 0
    for z in r['zones']:
        if any(v['halt'] for v in z['fam'].values()): sides |= 1 if z['side'] == 'L' else 2
    if sides and not os.path.exists(os.path.join(out, r['machine'] + '.json')): jobs.append((r['machine'], sides))
print(jobs, flush=True)
def go(j):
    m, sides = j
    env = dict(os.environ, TMPL='near', SIDES=str(sides), FAMS='obs,mut1,mk,mkp,unif')
    r = subprocess.run([os.environ.get('EF', 'endfuzz'), m, T, '11', W, TC], capture_output=True, text=True, env=env)
    open('/tmp/c_' + m, 'w').write(r.stdout)
    subprocess.run(['cp', '/tmp/c_' + m, os.path.join(out, m + '.json')])
    return m
with Pool(4) as p:
    for i, m in enumerate(p.imap_unordered(go, jobs)): print(i, m, flush=True)
