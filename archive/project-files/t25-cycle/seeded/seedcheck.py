import sys, time, collections, re
sys.path.insert(0, '.')
from seeds import *
import splitcross
from go2 import norm, key, handle_touch
import regroup
regroup.OPT.update({'lits': True, 'const': True})
regroup.LIB[:] = [LC, RF]
def canon_cfg(c):
    c = norm(Config(list(c.left), c.state, list(c.right)))
    return c.state, rot_left(c.left), rot_left(c.right)
class Renorm(Exception): pass
def nreg(c): return sum(isinstance(t, Region) for t in list(c.left) + list(c.right))
class SeedSet:
    def __init__(self, configs):
        import random
        self.rng = random.Random(1); self.index = {}
        self.items = []; self.by = collections.defaultdict(list); seen = set()
        for c in configs:
            k = re.sub(r'n\d+', 'n', key(norm(c)))
            k0 = re.sub(r'>=\d+', '', re.sub(r'n\d+', 'n', key(c)))
            if k0 not in self.index: self.index[k0] = len(self.index)
            if k in seen: continue
            seen.add(k)
            st, L, R = canon_cfg(c)
            i = len(self.items); self.items.append((k, st, L, R, c))
            self.by[(st, sum(isinstance(t, Region) for t in L + R))].append(i)
    def find2(self, c):
        import concheck
        ks = set()
        for t in range(3):
            k = concheck.shape_key(c, self.rng, key)
            if k is None or k not in self.index: return None
            ks.add(self.index[k])
        return min(ks)
    def find(self, c):
        cand = self.by.get((c.state, nreg(c)))
        if not cand: return None
        st, L, R = canon_cfg(c)
        for i in cand:
            k, s2, L2, R2, _ = self.items[i]
            if covers(L2, L) and covers(R2, R): return i
        return None
def check_seed(S, i, max_events=200, max_moves=20000):
    start = S.items[i][4]
    work = collections.deque([(Config(list(start.left), start.state, list(start.right)), 0)])
    visited = set(); edges = collections.Counter(); bad = []; stats = collections.Counter(); ev = 0
    while work and ev < max_events:
        c, moved = work.popleft(); ev += 1
        try: c = norm(c)
        except Exception: pass
        kk = key(c)
        if kk in visited: stats['dup'] += 1; continue
        visited.add(kk)
        cnt = [moved]; lastd = [None]; base = len(c.left) + len(c.right)
        def stop(cf):
            r = cf.right[0] if cf.right else None
            d = None
            if isinstance(r, int):
                tr = M.table[cf.state][r]
                d = tr[1] if tr else None
            elif isinstance(r, Blank):
                tr = M.table[cf.state][0]; d = tr[1] if tr else None
            turned = d is not None and lastd[0] is not None and d != lastd[0]
            if d is not None: lastd[0] = d
            if cnt[0] > 0 and turned:
                j = S.find2(cf)
                if j is not None:
                    stop.hit = j; return True
                if len(cf.left) + len(cf.right) > base + 16:
                    raise Renorm()
            cnt[0] += 1; return False
        stop.hit = None
        try:
            run(M, c, stop, max_moves=max_moves, rotate=True)
            edges[stop.hit] += 1; continue
        except Renorm:
            stats['renorm'] += 1; work.append((Config(list(c.left), c.state, list(c.right)), cnt[0])); continue
        except Halted:
            bad.append(('HALT', str(c))); continue
        except NeedSplit as ex:
            rep = ex.args[0]; vs = list(rep.n.c)
            if not vs: bad.append(('weird', str(c))); continue
            v = vs[0]
            for e in (Lin(0), Lin(v) + 1):
                work.append((Config(subst(c.left, v, e), c.state, subst(c.right, v, e)), cnt[0]))
            stats['split'] += 1; continue
        except TouchContext as ex:
            t = ex.args[0]
            if not isinstance(t, Region): bad.append(('ctx', str(c))); continue
            try: outs, kind = handle_touch(c, t)
            except Exception as e: bad.append(('herr', str(e))); continue
            stats[kind] += 1
            for o in outs: work.append((o, cnt[0] + 1))
        except RuntimeError:
            bad.append(('long', str(c)[:300]))
    if work: bad.append(('budget', len(work)))
    return edges, bad, stats
if __name__ == '__main__':
    import pickle, json, os
    reps, cnt = pickle.load(open(os.environ.get('SEEDS', 'seeds2.pkl'), 'rb'))
    order = sorted(reps, key=lambda k: -cnt[k])
    S = SeedSet([reps[k][1] for k in order])
    raw = {k: i for i, k in enumerate(order)}
    # items index -> raw id
    a, b, budget, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    import os
    ONLY = set(map(int, open(os.environ['ONLY']).read().split())) if os.environ.get('ONLY') else None
    f = open(out, 'w')
    for i in range(len(S.items)):
        rid = None
        for k in order:
            if S.items[i][4] is reps[k][1]: rid = raw[k]; break
        if rid is None or not (a <= rid < b): continue
        if ONLY is not None and rid not in ONLY: continue
        t = time.time()
        edges, bad, stats = check_seed(S, i, max_events=budget)
        f.write(json.dumps({'seed': rid, 'edges': {str(k): v for k, v in edges.items()}, 'bad': [(x[0], str(x[1])[:400]) for x in bad], 'stats': dict(stats), 'sec': round(time.time() - t, 1)}) + '\n'); f.flush()
