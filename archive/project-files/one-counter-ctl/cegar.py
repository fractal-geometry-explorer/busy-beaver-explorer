"""CEGAR search for a one-counter closed tape language.
Unknowns: for each side, a deterministic automaton with n states reading the rest of that side (beyond a window of
k exact cells) from the far end, and a counter increment a[q][x] in {0,1}.  Each candidate is checked by occ2 in
exact-counter mode (bound B); a reachable halt gives a set of automaton facts it depends on, which is blocked.
A candidate with no exact halt goes to the threshold check (a finite certificate) and to Spacer (relational)."""
import sys, subprocess, itertools, json, time
from pysat.solvers import Cadical153
from occ_chc import solve as chc_solve, RULES

def run(m, k, n, B, maxit, tlimit, spacer_s=30, maxst=2000000):
    vid = {}
    def V(*key):
        if key not in vid: vid[key] = len(vid) + 1
        return vid[key]
    S = Cadical153()
    for side in (0, 1):
        for q in range(n):
            for x in (0, 1):
                lits = [V('d', side, q, x, t) for t in range(n)]
                S.add_clause(lits)
                for a_, b_ in itertools.combinations(lits, 2): S.add_clause([-a_, -b_])
        S.add_clause([V('d', side, 0, 0, 0)]); S.add_clause([-V('a', side, 0, 0)])
        # symmetry: state t>0 first used after state t-1 in order (q,x)
        if n > 2:
            order = [(q, x) for q in range(n) for x in (0, 1)]
            for t in range(2, n):
                for i, (q, x) in enumerate(order):
                    # if d[q][x]=t then some earlier slot targets t-1
                    earlier = [V('d', side, q2, x2, t - 1) for (q2, x2) in order[:i]]
                    S.add_clause([-V('d', side, q, x, t)] + earlier)
    it = 0; t0 = time.time(); found = []
    while it < maxit and time.time() - t0 < tlimit:
        if not S.solve(): return ('EXHAUSTED', it, found)
        model = set(l for l in S.get_model() if l > 0)
        spec = []
        for side in (0, 1):
            d = ''.join(str(next(t for t in range(n) if V('d', side, q, x, t) in model)) for q in range(n) for x in (0, 1))
            a = ''.join('1' if V('a', side, q, x) in model else '0' for q in range(n) for x in (0, 1))
            spec.append('%d/%s/%s' % (n, d, a))
        out = subprocess.run(['./occ2', m, str(k), spec[0], spec[1], 'X', str(B), str(maxst), 'path'],
                             capture_output=True, text=True).stdout.splitlines()
        it += 1
        head = out[0]
        if head.startswith('HALT_X'):
            cl = set()
            for line in out[1:]:
                _, side, q, x, t, a = map(int, line.split()[0:1] and line.split()[1:]) if False else [0] + list(map(int, line.split()[1:]))
                cl.add(-V('d', side, q, x, t))
                cl.add(-V('a', side, q, x) if a else V('a', side, q, x))
            S.add_clause(sorted(cl))
            continue
        # survivor
        rec = {'spec': spec, 'x': head}
        if head.startswith('CAP'):
            rec['res'] = 'CAP'
        else:
            tt = subprocess.run(['./occ2', m, str(k), spec[0], spec[1], 'T', str(B), str(maxst)],
                                capture_output=True, text=True).stdout.strip()
            rec['t'] = tt
            if tt.startswith('PROVED'):
                rec['res'] = 'PROVED_T'; found.append(rec); return ('PROVED', it, found)
            rec['res'] = 'SPACER?'
        found.append(rec)
        # block this exact candidate
        cl = []
        for side in (0, 1):
            for q in range(n):
                for x in (0, 1):
                    t = next(t for t in range(n) if V('d', side, q, x, t) in model)
                    cl.append(-V('d', side, q, x, t))
                    cl.append(-V('a', side, q, x) if V('a', side, q, x) in model else V('a', side, q, x))
        S.add_clause(cl)
    return ('LIMIT', it, found)

if __name__ == '__main__':
    m = sys.argv[1]; k = int(sys.argv[2]); n = int(sys.argv[3]); B = int(sys.argv[4])
    r = run(m, k, n, B, int(sys.argv[5]), float(sys.argv[6]))
    print(m, k, n, B, r[0], 'iters=%d' % r[1], 'survivors=%d' % len(r[2]))
    for f in r[2][:5]: print(' ', f)
