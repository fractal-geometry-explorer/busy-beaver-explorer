import sys, os, json, multiprocessing as mp, time
from absres import run
from allmodels import MODELS
GRID = [(T, M) for M in (1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 36) for T in (2, 4, 8)]
def one(args):
    nm, T, M = args
    t = time.time()
    try: r = run(nm, T, M, maxcells=4000, tlimit=20)
    except Exception as e: r = {'result': 'error ' + repr(e)[:200]}
    r.update(T=T, M=M, secs=round(time.time() - t, 1)); return nm, r
if __name__ == '__main__':
    names = sys.argv[1:] or [m['name'] for m in MODELS]
    jobs = [(nm, T, M) for nm in names for T, M in GRID]
    out = {}
    with mp.Pool(int(os.environ.get("NPROC", "3"))) as p:
        for nm, r in p.imap_unordered(one, jobs):
            out.setdefault(nm, []).append(r)
            print(('CLOSED ' if r['result'].startswith('CLOSED') else 'job '), nm, r, flush=True)
    json.dump(out, open('results/absgrid.json', 'w'), indent=1)
    for nm, rs in out.items():
        c = {}
        for r in rs: c[r['result'].split(' ')[0]] = c.get(r['result'].split(' ')[0], 0) + 1
        print(nm, c, flush=True)
