"""Merge long2/long3 records into holdouts/regaccel.json where they beat the stored run (same K/orient)."""
import json, sys
R = '/home/user/busy-beaver-explorer/holdouts/regaccel.json'
D = '/mnt/project-files/halt-hunt/regaccel/long2/'
d = json.load(open(R))
checks = {}
for f in ('checks_new.jsonl',):
    for l in open(D + f):
        if l.strip().startswith('{'): x = json.loads(l); checks[x['machine']] = x
for l in open('/mnt/project-files/halt-hunt/regaccel/checks.jsonl'):
    x = json.loads(l); checks.setdefault(x['machine'], x)
recs = {}
for f in ('long2.jsonl', 'long3.jsonl'):
    for l in open(D + f):
        x = json.loads(l)
        if x['machine'] not in recs or x['digits'] > recs[x['machine']]['digits']: recs[x['machine']] = x
n = 0
for m, x in sorted(recs.items()):
    assert x['result'] == 'running', x
    old = d.get(m)
    if old and x['digits'] <= old['digits']: continue
    c = checks.get(m)
    if old: c = {k: old[k] for k in ('snap_steps', 'snapshots', 'snap_bad')} | {'K': old['K'], 'orient': old['orient']}
    if not c or (c['K'], c['orient']) != (x['K'], x['orient']) or c['snap_bad'] != 0:
        print('no check for', m, file=sys.stderr); continue
    d[m] = {"K": x['K'], "date": x['date'], "digits": x['digits'], "lead": x['lead'], "orient": x['orient'],
            "result": "running", "seconds": x['seconds'], "snap_bad": 0, "snap_steps": c['snap_steps'], "snapshots": c['snapshots']}
    n += 1
json.dump(d, open(R, 'w'), indent=1, sort_keys=True); open(R, 'a').write('\n')
print('updated', n)
