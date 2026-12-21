"""Batch of existing accelerators over the 51 plain-simulation-only holdouts (longrun job; shard i/n).
Per machine: rleaccel_auto.py for AUTO s; blockjump run.py for BJ s on G11/G12/G13/Collatz machines.
Results (one JSON per shard) in $LR_CKPT/results.json."""
import sys, os, json, subprocess, time
REPO = os.environ.get('BBREPO', '/home/user/busy-beaver-explorer')
AUTO = float(os.environ.get('AUTO', 600)); BJ = float(os.environ.get('BJ', 600))
sys.path.insert(0, REPO + '/tools/py/blockjump')
from sweep import parse_log
i, n = map(int, sys.argv[1].split('/'))
rows = [l.split() for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'machines51.txt')) if l.strip()]
tasks = []
for k, (m, g) in enumerate(rows):
    tasks.append((m, 'auto'))
    if g in ('G11', 'G12', 'G13', 'Collatz'): tasks.append((m, 'blockjump'))
TOOLS = os.environ.get('TOOLS', 'auto,blockjump').split(',')
skip = set(json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'skip.json')))) if os.path.exists(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'skip.json')) else set()
tasks = [t for t in tasks if t[1] in TOOLS and t[0] + '|' + t[1] not in skip]
tasks = tasks[i::n]
import longrun
st = longrun.load(default={'res': {}})
tmp = os.environ['LR_CKPT'] + '/../a51tmp'; os.makedirs(tmp, exist_ok=True)
for m, tool in tasks:
    key = m + '|' + tool
    if key in st['res']: continue
    t0 = time.time()
    if tool == 'auto':
        try:
            p = subprocess.run([sys.executable, REPO + '/tools/py/bbtools/rleaccel_auto.py', m, str(AUTO), '--json'],
                               capture_output=True, text=True, timeout=AUTO * 1.6 + 120)
            out = [l for l in p.stdout.splitlines() if l.startswith('{')]
            r = json.loads(out[-1]) if out else {'result': 'error', 'err': p.stderr[-400:]}
        except subprocess.TimeoutExpired:
            r = {'result': 'killed'}
    else:
        log = os.path.join(tmp, m + '.log')
        try:
            p = subprocess.run([sys.executable, REPO + '/tools/py/blockjump/run.py', m, '1e100000', log, '--wall', str(BJ)],
                               capture_output=True, text=True, timeout=BJ * 1.5 + 120)
            how = 'ok' if p.returncode == 0 else 'rc %d %s' % (p.returncode, p.stderr[-300:])
        except subprocess.TimeoutExpired:
            how = 'killed'
        r = parse_log(log); r.pop('Tval', None); r['end'] = how
        import math
        r['log10'] = round(math.log10(r['t']), 3) if r['t'] else 0
        r['t'] = str(r['t'])
    r['secs'] = round(time.time() - t0, 1)
    st['res'][key] = r
    print(key, json.dumps(r)[:300], flush=True)
    longrun.atomic_write('results.json', json.dumps(st['res'], indent=0))
    longrun.save(st, progress='%d/%d tasks' % (len(st['res']), len(tasks)))
print('done'); sys.exit(0)
