"""Check the tapes a sweep recorded against plain simulation (tapeat.c): every kept T line must match exactly
(step, leftmost cell, head, state, cells; the near-miss count is not compared).
    python3 validate.py results.json [machine ...]"""
import sys, json, subprocess, os
HERE = os.path.dirname(os.path.abspath(__file__))
exe = '/tmp/tapeat_bj'
if not os.path.exists(exe):
    subprocess.check_call(['gcc', '-O3', '-o', exe, os.path.join(HERE, 'tapeat.c')])
res = json.load(open(sys.argv[1]))
only = set(sys.argv[2:])
tot = bad = 0
for m, r in res.items():
    if only and m not in only: continue
    Ts = r.get('Tval') or []
    if not Ts: continue
    ts = [l.split()[1] for l in Ts]
    out = subprocess.run([exe, m] + ts, capture_output=True, text=True).stdout.splitlines()
    ok = 0
    for l, o in zip(Ts, out):
        a = l.split(); b = o.split()
        if a[1:5] + a[6:] == b[0:4] + b[5:]: ok += 1
    tot += len(Ts); bad += len(Ts) - ok
    print('%s %d/%d identical%s' % (m, ok, len(Ts), '' if ok == len(Ts) else '  MISMATCH'), flush=True)
print('total', tot, 'mismatches', bad)
