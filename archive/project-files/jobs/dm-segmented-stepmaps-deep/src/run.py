#!/usr/bin/env python3
"""Run each native step-map runner (DeepMind segmented reductions, cryptids PRs 70-74) for BUDGET seconds,
4 at a time; results (macro steps reached, final state repr size, HALT if the map returned none) per machine."""
import subprocess, os, sys, time, json
import longrun
BUDGET = int(os.environ.get('BUDGET', '300'))
ms = [l.split() for l in open('machines.txt') if l.strip()]
st = longrun.load(default={'done': {}})
todo = [(b, m) for b, m in ms if m not in st['done']]
running = {}
while todo or running:
    while todo and len(running) < 4 and longrun.time_left() > BUDGET + 120:
        b, m = todo.pop(0)
        p = subprocess.Popen(['./' + b + '.exe', str(BUDGET)], stdout=subprocess.PIPE, text=True)
        running[p] = (b, m)
    if not running:
        break
    time.sleep(5)
    for p in list(running):
        if p.poll() is not None:
            b, m = running.pop(p)
            out = p.stdout.read().split('\n')
            prog = [l.split()[1:] for l in out if l.startswith('PROG')]
            last = [l for l in out if l.startswith(('END', 'HALT'))]
            st['done'][m] = {'result': last[0] if last else 'CRASH rc=%s' % p.returncode, 'progress': prog[::5],
                             'budget_s': BUDGET}
            longrun.save(st, progress='%d/%d machines, halts: %d' % (len(st['done']), len(ms),
                         sum(1 for v in st['done'].values() if v['result'].startswith('HALT'))))
if len(st['done']) == len(ms):
    longrun.atomic_write('results.json', json.dumps(st['done'], indent=1).encode())
    longrun.save(st, progress='%d/%d machines, halts: %d (complete)' % (len(st['done']), len(ms),
                 sum(1 for v in st['done'].values() if v['result'].startswith('HALT'))))
    sys.exit(0)
while True:          # not enough time left in this chunk for another machine: wait for the wrapper to end it
    time.sleep(30)
