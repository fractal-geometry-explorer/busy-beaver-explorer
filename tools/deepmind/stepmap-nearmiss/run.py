#!/usr/bin/env python3
"""Near-miss runs of DeepMind's segmented step maps (lead 32): each nNNN.exe iterates the map to 1e9 macro steps
(or BUDGET seconds), logging the distance of every state to the map's halting arms. 3 at a time."""
import subprocess, os, sys, time, json
import longrun
BUDGET = int(os.environ.get('BUDGET', '1500')); N = os.environ.get('NSTEPS', '1000000000')
ms = [l.split() for l in open('machines_nm.txt') if l.strip()]
st = longrun.load(default={'done': {}})
todo = [(b, m) for b, m in ms if m not in st['done']]
running = {}
while todo or running:
    while todo and len(running) < 3 and longrun.time_left() > BUDGET + 180:
        b, m = todo.pop(0)
        f = open('out_%s.txt' % b, 'w')
        p = subprocess.Popen(['timeout', str(BUDGET), './n' + b[1:] + '.exe', N], stdout=f, text=True)
        running[p] = (b, m, f, time.time())
    if not running:
        break
    time.sleep(5)
    for p in list(running):
        if p.poll() is not None:
            b, m, f, t0 = running.pop(p); f.close()
            out = open('out_%s.txt' % b).read().split('\n')
            fin = [l for l in out if l.startswith(('END', 'HALT'))]
            prog = [l for l in out if l.startswith('PROG')]
            samp = [l for l in out if l.startswith('SAMP')]
            st['done'][m] = {'id': b, 'final': fin[0] if fin else None, 'last_prog': prog[-1] if prog else None,
                             'samp': samp[0] if samp else None, 'rc': p.returncode, 'seconds': round(time.time() - t0)}
            longrun.save(st, progress='%d/%d machines, halts: %d' % (len(st['done']), len(ms),
                         sum(1 for v in st['done'].values() if (v['final'] or '').startswith('HALT'))))
if len(st['done']) == len(ms):
    longrun.atomic_write('results.json', json.dumps(st['done'], indent=1).encode())
    longrun.save(st, progress='%d/%d machines done' % (len(st['done']), len(ms)))
    sys.exit(0)
while True:
    time.sleep(30)
