"""Grid screen: every model x abstraction spec x direction, one process per run with a hard timeout.
usage: python3 grid.py OUT.jsonl [names-prefix ...]   (resumes: skips runs already in OUT)"""
import sys, os, json, time, multiprocessing as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from absfix import screen, modes_of, load
from allmodels import MODELS
from newmodels import NEW
MODELS = MODELS + NEW
import islpy as isl
NPROC = int(os.environ.get('NPROC', 4)); TL = int(os.environ.get('TL', 20))
MS = [2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 32, 36, 48, 64, 81, 128, 243, 256, 1024, 4096, 65536]
def specs(M):
    U = isl.UnionSet(M['universe']); d = max(modes_of(U).values())
    out = []
    for T in (3, 8):
        for m in MS:
            out.append(('fwd', T, m, -1))
            if m <= 16: out.append(('bwd', T, m, -1))
    for i in range(d):
        for m in (2, 3, 4, 8, 9, 16, 27, 64, 256, 4096):
            out.append(('fwd', 6, m, i))
    return out
def job(M, sp, q):
    dr, T, m, free = sp
    tm = (lambda mode, i: (0, 1) if i == free else (T, m))
    try: r = screen(M, tm, tlimit=TL, direction=dr)
    except Exception as e: r = {'res': 'error', 'err': str(e)[:200]}
    q.put(r)
if __name__ == '__main__':
    out = sys.argv[1]; pref = sys.argv[2:]
    done = set()
    if os.path.exists(out):
        for l in open(out): d = json.loads(l); done.add((d['name'], tuple(d['spec'])))
    tasks = [(M, sp) for M in MODELS if not pref or any(M['name'].startswith(p) for p in pref) for sp in specs(M)]
    tasks = [t for t in tasks if (t[0]['name'], tuple(t[1])) not in done]
    print(len(tasks), 'runs', flush=True)
    running = []; f = open(out, 'a')
    while tasks or running:
        while tasks and len(running) < NPROC:
            M, sp = tasks.pop(0); q = mp.Queue(); p = mp.Process(target=job, args=(M, sp, q)); p.start()
            running.append((p, q, M, sp, time.time()))
        time.sleep(0.05)
        for r in list(running):
            p, q, M, sp, t0 = r
            res = None
            if not q.empty(): res = q.get(); p.join()
            elif time.time() - t0 > TL + 15: p.terminate(); p.join(); res = {'res': 'hardtime'}
            elif not p.is_alive() and q.empty(): res = {'res': 'died'}
            if res is not None:
                running.remove(r); res.update(name=M['name'], spec=list(sp))
                f.write(json.dumps(res) + '\n'); f.flush()
                if res['res'] == 'CLOSED': print('CLOSED', M['name'], sp, flush=True)
