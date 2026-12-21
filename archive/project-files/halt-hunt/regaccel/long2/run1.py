"""Run one machine with regaccel.Sim for SECONDS and append a JSON record (same fields as long.jsonl) to OUT."""
import sys, time, json, threading, resource
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/py/bbtools')
sys.set_int_max_str_digits(0); sys.setrecursionlimit(1000000)
import os; threading.stack_size(int(os.environ.get('STACK_MB','512'))*1024*1024); sys.setrecursionlimit(int(os.environ.get('RECLIM','1000000')))
import regaccel as G
_srl = sys.setrecursionlimit; _RL = int(os.environ.get('RECLIM','1000000')); sys.setrecursionlimit = lambda n: _srl(max(n, _RL))
m, orient, K, sec, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), float(sys.argv[4]), sys.argv[5]
res = {}
def go():
    mm = G.mirror(m) if orient == 'mir' else m
    s = G.Sim(mm, K); t = time.time()
    try:
        s.run(sec)
    except MemoryError:
        res['err'] = 'MemoryError'
    res['s'] = s; res['t'] = time.time() - t
th = threading.Thread(target=go); th.start(); th.join()
s = res['s']
d = G.ndigits(s.steps)
lead = str(s.steps)[:6] if d < 3000 else str(s.steps // 10 ** (d - 6))
# ndigits may overestimate by one for huge n; then the quotient has 5 digits
if len(lead) < 6: d -= 1; lead = str(s.steps // 10 ** (d - 6))[:6]
r = {"machine": m, "orient": orient, "K": K, "seconds": round(res['t']),
     "result": "halt" if s.halted else ("nonhalt:" + s.nonhalt if s.nonhalt else "running"),
     "steps": str(s.steps) if (s.halted or d < 200) else None, "digits": d, "lead": lead,
     "nbasic": s.nbasic, "entries": s.nbuilt, "applications": s.napply, "cycles": s.ncycles, "clears": s.nclear,
     "maxrss_mb": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024, "err": res.get('err'),
     "tape": s.tape_str(300), "date": time.strftime('%Y-%m-%d')}
with open(out, 'a') as f:
    f.write(json.dumps(r) + "\n")
print(m, r['result'], d, r['maxrss_mb'], flush=True)
