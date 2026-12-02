"""longrun driver: a list of SAT closed-language instances for one machine, each with a time cap.
usage: satsweep.py MACHINE SPEC   SPEC: ';'-separated items 'free:nL,nR,mode' or 'fixL:m,k,nR'
Results in $LR_CKPT/state (via longrun.save) and $LR_CKPT/results.json."""
import sys, os, time, json, threading
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(1, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../../tools/py'))  # satctl.py (the job folder holds a copy)
import longrun
from pysat.solvers import Cadical153
import satctl, satfixL
M, SPEC = sys.argv[1], sys.argv[2]
items = [x for x in SPEC.split(';') if x]
st = longrun.load(default={"done": {}})
CAP = 95 * 60
def run(item):
    kind, args = item.split(':'); a = args.split(',')
    if kind == 'free':
        pool, cl = satctl.build(M, int(a[0]), int(a[1]), a[2]); DL = None
    else:
        DL, _ = satfixL.leftdfa(int(a[0]), int(a[1])); pool, cl = satfixL.build(M, DL, int(a[2]))
    S = Cadical153(bootstrap_with=cl)
    cap = min(CAP, longrun.time_left() - 90)
    if cap < 60: return None
    timer = threading.Timer(cap, S.interrupt); timer.start(); t = time.time()
    r = S.solve_limited(expect_interrupt=True); timer.cancel(); el = round(time.time() - t, 1)
    if r is None:
        return {"result": "TIMEOUT", "s": el, "clauses": len(cl)} if (el >= cap - 5 and cap >= 3600) else None
    if r is False: return {"result": "UNSAT", "s": el, "clauses": len(cl)}
    model = set(x for x in S.get_model() if x > 0)
    out = {"result": "SAT", "s": el}
    if kind == 'free':
        nL, nR = int(a[0]), int(a[1])
        DL = [[[j for j in range(nL) if pool.id(('dL', i, c, j)) in model] for c in (0, 1)] for i in range(nL)]
    else: nR = int(a[2])
    DR = [[[j for j in range(nR) if pool.id(('dR', i, c, j)) in model] for c in (0, 1)] for i in range(nR)]
    Ss = [(q, l, r) for q in range(6) for l in range(len(DL)) for r in range(nR) if pool.id(('s', q, l, r)) in model]
    out["verify"] = str(satctl.verify(M, DL, DR, Ss)); out["DL"] = DL; out["DR"] = DR
    return out
for it in items:
    if it in st["done"]: continue
    longrun.save(st, progress="running %s; done %d/%d" % (it, len(st["done"]), len(items)))
    res = run(it)
    if res is None:
        longrun.save(st, progress="waiting for next chunk (deadline) before %s" % it)
        while True: time.sleep(30)
    st["done"][it] = res
    longrun.atomic_write("results.json", json.dumps(st["done"], indent=1))
    longrun.save(st, progress="done %d/%d; last %s %s" % (len(st["done"]), len(items), it, res["result"]))
    if res["result"] == "SAT": break
sys.exit(0)
