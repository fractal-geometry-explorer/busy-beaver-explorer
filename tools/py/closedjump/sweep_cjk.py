"""Sweep cjk.py over a machine list: python3 sweep_cjk.py LIST OUT.jsonl [K] [SECONDS] [WORKERS]
One JSON line per machine: certificate (verified by verify_cjk.py) or failure counts. Resumes: machines already in
OUT are skipped."""
import sys, json, os, signal, time
from collections import Counter
from multiprocessing import Pool
import cjk, verify_cjk

def one(a):
    m, K, sec = a
    st = Counter(); t0 = time.time()
    def alarm(*_): raise TimeoutError
    signal.signal(signal.SIGALRM, alarm); signal.alarm(sec)
    try:
        c = cjk.search(m, K, stats=st)
    except TimeoutError:
        c = 'timeout'
    finally:
        signal.alarm(0)
    r = dict(m=m, K=K, sec=round(time.time() - t0, 1), r=dict(st))
    if isinstance(c, dict):
        r['cert'] = c
        try:
            verify_cjk.check(c, reach=c.get('t', 0) <= 10**7); r['verified'] = True
        except Exception as e:
            r['verified'] = repr(e)
    else:
        r['cert'] = c
    return r

if __name__ == '__main__':
    lst, out = sys.argv[1], sys.argv[2]
    K = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    sec = int(sys.argv[4]) if len(sys.argv) > 4 else 300
    nw = int(sys.argv[5]) if len(sys.argv) > 5 else 4
    ms = [l.split()[-1] for l in open(lst) if l.strip()]
    done = set()
    if os.path.exists(out):
        done = {json.loads(l)['m'] for l in open(out) if l.strip()}
    todo = [(m, K, sec) for m in ms if m not in done]
    with Pool(nw) as p, open(out, 'a') as f:
        for r in p.imap_unordered(one, todo):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(r['m'], r['sec'], 'CERT' if isinstance(r['cert'], dict) else r['cert'], r.get('verified', ''), flush=True)
