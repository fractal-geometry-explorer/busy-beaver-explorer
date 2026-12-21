# sweep.py LIST OUT.jsonl [WMAX] : block-token window FAR over a list of machines; resumable (skips done keys)
import sys, os, json, subprocess, time
from multiprocessing import Pool
LIST, OUT = sys.argv[1], sys.argv[2]; WMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 8
EXE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'blkfar')
deadline = float(os.environ.get('LR_DEADLINE', time.time() + 1e9))
PARAMS = [(2,1,2),(3,1,3),(4,1,3),(6,1,4),(1,2,3),(2,2,3),(3,2,3),(1,3,3),(2,3,3),(1,4,3),(2,4,3),(1,6,3),(4,2,4),(3,4,4)]
def job(a):
    m, mir, d, (kd, md, ks), modm = a
    key = '%s|%d|d%d|%d,%d,%d|m%d' % (m, mir, d, kd, md, ks, modm)
    res = []
    for w in range(1, WMAX + 1):
        if time.time() > deadline - 60: return key, None
        env = dict(os.environ, WIN=str(w), MODM=str(modm))
        dfa = '/tmp/blk_%s.dfa' % key.replace('|', '_').replace(',', '-')
        try: o = subprocess.run([EXE, m, str(mir), str(d), str(kd), str(md), str(ks), '0', '2000000', '1', dfa],
                                capture_output=True, text=True, env=env, timeout=120).stdout.strip()
        except subprocess.TimeoutExpired: o = 'TIMEOUT'
        st = o.split()[0] if o else 'ERR'
        res.append(st[0])
        if st == 'CLOSED':
            return key, {'w': w, 'closed': o, 'dfa': open(dfa).read()}
        if st in ('LIMIT', 'TIMEOUT', 'ERR'): break
    return key, {'r': ''.join(res)}
if __name__ == '__main__':
    done = set()
    if os.path.exists(OUT):
        for l in open(OUT):
            try: done.add(json.loads(l)['k'])
            except Exception: pass
    ms = [l.split()[0] for l in open(LIST) if l.strip()]
    jobs = [(m, mir, d, p, modm) for m in ms for mir in (0, 1) for d in (0, 1) for p in PARAMS for modm in (1, 2, 3)]
    jobs = [j for j in jobs if '%s|%d|d%d|%d,%d,%d|m%d' % (j[0], j[1], j[2], *j[3], j[4]) not in done]
    print(len(jobs), 'jobs', flush=True)
    f = open(OUT, 'a'); n = 0; t0 = time.time()
    with Pool(int(os.environ.get('NPROC', '4'))) as pool:
        for key, r in pool.imap_unordered(job, jobs, chunksize=4):
            if r is None: continue
            f.write(json.dumps({'k': key, **r}) + '\n'); n += 1
            if 'closed' in r: print('CLOSED', key, r['closed'], flush=True)
            if n % 500 == 0: f.flush(); print(n, 'done', int(time.time() - t0), 's', flush=True)
            if time.time() > deadline - 60: break
    f.close()
    sys.exit(10 if time.time() > deadline - 60 else 0)
