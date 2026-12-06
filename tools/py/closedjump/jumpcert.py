"""Try closed-jump certificates at the configurations blockjump reached (T lines of a log or of sweep results).

    python3 jumpcert.py results.json out.jsonl        # sweep.py output: Tval lines and last_T per machine
    python3 jumpcert.py --log MACHINE log.txt out.jsonl

A T line is 'T step leftmost head state e1 cells'. From each, the run is continued directly for up to 2*10^5 steps
and a certificate is tried at a few points (the hottest cells as hub). Certificates carry t (the step) and
reach='blockjump' (the configuration rests on the accelerator's exact computation, checked against C to 6.65e11 on
one machine); verify_cert.py --from-config checks everything but the reachability."""
import sys, json
from collections import Counter
import cj

def from_T(line):
    p = line.split()
    t, lo, pos, st, s = int(p[1]), int(p[2]), int(p[3]), 'ABCDEF'.index(p[4]), p[6]
    cells = {lo + i: 1 for i, ch in enumerate(s) if ch == '1'}
    return t, cells, pos, st

def try_line(m, line):
    T = cj.parse(m); t, cells, pos, st = from_T(line)
    for n in (0, 2000, 20000, 200000):
        cnt = Counter(); c = dict(cells)
        p2, s2, k, h = cj.direct(T, c, pos, st, n, cb=lambda p, s: cnt.__setitem__(p, cnt[p] + 1))
        if h: return dict(halt=t + k)
        hot = [p for p, _ in cnt.most_common(2)] or [p2]
        for target in hot:
            c3 = dict(c); p3, s3, t3 = p2, s2, t + k
            for _ in range(100000):
                if p3 == target: break
                tr = T[(s3, c3.get(p3, 0))]
                if tr is None: break
                c3[p3] = tr[0]; p3 += tr[1]; s3 = tr[2]; t3 += 1
            if p3 != target: continue
            for a, b in ((0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6)):
                try:
                    cert = cj.certify(T, c3, p3, s3, p3 - a, p3 + b, cj.WIDTHS)
                except cj.Fail:
                    continue
                cert.update(machine=m, t=t3, reach='blockjump', from_T=line[:200])
                return cert
    return None

if __name__ == '__main__':
    if sys.argv[1] == '--log':
        m = sys.argv[2]; lines = [l for l in open(sys.argv[3]) if l.startswith('T ')]; jobs = {m: lines}; out = sys.argv[4]
    else:
        res = json.load(open(sys.argv[1])); out = sys.argv[2]; jobs = {}
        for m, r in res.items():
            ls = list(r.get('Tval') or [])
            if r.get('last_T') and not r['last_T'].endswith('...'): ls.append(r['last_T'])
            if ls: jobs[m] = ls
    with open(out, 'w') as f:
        for m, ls in jobs.items():
            for line in ls[-6:]:
                try: c = try_line(m, line)
                except Exception as e: c = None
                if c:
                    print(json.dumps(c), file=f, flush=True); print(m, 'CERT' if 'W' in c else c, flush=True); break
