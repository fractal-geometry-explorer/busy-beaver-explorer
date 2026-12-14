"""cascade_lean.py: the family closure of cascade_auto.py, exported as data for lean/Auto.lean's checker.

Same objects as cascade_auto.py, with two changes so that every object is a statement Lean can check:
- states that answer like a protocol (collapsed) promise "the protocol's answer, or NEXT" for every call, since a
  call into them may reach the far end again (the next overflow);
- the far end is 6 blank cells in front of a tape about which nothing is promised (NEXT for every call).
For every edge (a word in front of an object gives an object) it computes the entries (word, behind state, target
state) that lean/Auto.lean's `check` needs, as the greatest relation closed under the Lean semantics (`lrun`).
usage: python3 cascade_lean.py [--lean OUT.lean]
"""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cascade_auto.py')).read().split("if __name__ == '__main__':")[0])

def add_next_to_qs(O):
    g = {}
    for n, tr in O.g.items():
        if isinstance(n, tuple) and n and n[0] == 'QS':
            g[n] = {c: frozenset(set(o) | {('NEXT', None)}) for c, o in tr.items()}
        else:
            g[n] = tr
    return Obj(g, O.start)

def norm2(O):
    key, C = canon(add_next_to_qs(collapse(O, may)))
    return key, C

def compose_raw(word, B, maxsteps=600):
    """a region with no protocol (the blank far end): every call A, C, D, exact for K calls, no value left open"""
    g = {}; start = (tw(word), B.start, ('post', 0)); todo = [start]
    while todo:
        st = todo.pop()
        if st in g: continue
        g[st] = {}
        for c in CALLS:
            outs = set(); frontier = [(st[0], st[1], len(st[0]) - 1, c, 0)]
            while frontier:
                cl, bs, pos, q, n = frontier.pop()
                if n > maxsteps: outs.add(('ERR', None)); continue
                if pos < 0:
                    tr = B.g.get(bs, {}).get(q)
                    if tr is None: outs.add(('ERR', None)); continue
                    for a, nbs in tr:
                        if nbs is None: outs.add((a, None)); continue
                        frontier.append((cl, nbs, 0, a, n + 1))
                    continue
                if pos >= len(cl): outs.add((q, (cl, bs))); continue
                tt = T[(q, cl[pos])]
                if tt is None: outs.add(('HALT', None)); continue
                l = list(cl); l[pos] = tt[0]
                frontier.append((tuple(l), bs, pos + tt[1], tt[2], n + 1))
            if any(a == 'ERR' for a, _ in outs): continue
            o2 = set()
            for a, ns in outs:
                if ns is None: o2.add((a, None)); continue
                s2 = (ns[0], ns[1], ('post', min(K, st[2][1] + 1))); o2.add((a, s2)); todo.append(s2)
            g[st][c] = frozenset(o2)
    return Obj(g, start)

NEXTG = Obj({0: {c: frozenset([('NEXT', None)]) for c in CALLS}}, 0)

def family(base_digits=2):
    """objects and edges; returns objs {key: (C, p, desc)}, edges list (kind, row/word, behind key, target key)"""
    objs = {}; edges = []; frontier = []
    def add(O, p, desc):
        key, C = norm2(O); k = (key, p)
        if k not in objs:
            objs[k] = (C, p, desc); frontier.append(k)
        return k
    kN = ('NEXTG', None); objs[kN] = (NEXTG, None, 'nothing promised')
    keyE, CE = canon(end_aware(3, 0)); kE = (keyE, 'end'); objs[kE] = (CE, None, 'blank end')
    edges.append(('word', '000000', kN, kE))
    chain = ['t2'] + ['t0'] * base_digits
    kb = kE
    for r in chain:
        k2 = add(compose(r, objs[kb][0]), ROWS[r][1], (r, objs[kb][2]))
        edges.append(('row', r, kb, k2)); kb = k2
    start = kb
    frontier[:] = [start]
    while frontier:
        cur = frontier[:]; frontier.clear()
        for k in cur:
            B, p, desc = objs[k]
            for r in ('t0', 't1'):
                if ROWS[r][2] == p:
                    k2 = add(compose(r, B), ROWS[r][1], (r, desc))
                    edges.append(('row', r, k, k2))
    return objs, edges, start

# ---- Lean semantics ----------------------------------------------------------------------------------------
def lrun(Gb, fuel, w, j, i, s):
    """lean/Auto.lean's lrun: w nearest cell first; returns list of ('exit', s, w, j) / ('next',) or None"""
    if fuel == 0 or i >= len(w): return None
    tt = T[(s, w[i])]
    if tt is None: return None
    b2, d, s2 = tt[0], tt[1], tt[2]
    w2 = w[:i] + (b2,) + w[i + 1:]
    if d == 1:   # moves right in tape terms = towards index 0
        if i == 0: return [('exit', s2, w2, j)]
        return lrun(Gb, fuel - 1, w2, j, i - 1, s2)
    if i + 1 == len(w):
        outs = Gb.g.get(j, {}).get(s2)
        if outs is None: return None
        res = []
        for a, j2 in sorted(outs, key=str):
            if j2 is None: res.append(('next',)); continue
            r = lrun(Gb, fuel - 1, w2, j2, i, a)
            if r is None: return None
            res += r
        return res
    return lrun(Gb, fuel - 1, w2, j, i + 1, s2)

FUEL = 400
def entries(Gb, Gt, starts):
    """greatest set of (w, j, t) closed under check, restricted to what the starts reach; None if a start fails"""
    # reachable concrete pairs from the starts under every promised call of any target state
    cand = set(starts); todo = list(starts); runs = {}
    while todo:
        w, j, t = todo.pop()
        for c, outs in Gt.g[t].items():
            key = (w, j, c)
            if key not in runs: runs[key] = lrun(Gb, FUEL, w, j, 0, c)
            res = runs[key]
            if res is None: continue
            for o in res:
                if o[0] != 'exit': continue
                if ('NEXT', None) in outs: continue
                for a, t2 in outs:
                    if t2 is not None and a == o[1]:
                        e = (o[2], o[3], t2)
                        if e not in cand: cand.add(e); todo.append(e)
    rel = set(cand)
    changed = True
    while changed:
        changed = False
        for e in list(rel):
            w, j, t = e; ok = bool(w)
            for c, outs in Gt.g[t].items():
                res = runs.get((w, j, c)) if (w, j, c) in runs else lrun(Gb, FUEL, w, j, 0, c)
                if res is None: ok = False; break
                for o in res:
                    if o[0] == 'next':
                        if ('NEXT', None) not in outs: ok = False; break
                    elif ('NEXT', None) not in outs and not any(a == o[1] and t2 is not None and (o[2], o[3], t2) in rel for a, t2 in outs):
                        ok = False; break
                if not ok: break
            if not ok: rel.discard(e); changed = True
    if not all(s in rel for s in starts): return None
    # keep what the starts reach through the witnesses
    keep = set(); todo = list(starts)
    while todo:
        e = todo.pop()
        if e in keep: continue
        keep.add(e); w, j, t = e
        for c, outs in Gt.g[t].items():
            if ('NEXT', None) in outs: continue
            for o in runs.get((w, j, c)) or lrun(Gb, FUEL, w, j, 0, c):
                if o[0] != 'exit': continue
                for a, t2 in sorted(outs, key=str):
                    if a == o[1] and t2 is not None and (o[2], o[3], t2) in rel:
                        todo.append((o[2], o[3], t2)); break
    return sorted(keep, key=lambda e: (e[2], len(e[0]), e[0], e[1]))

def lean_word(s):   # left-to-right string -> nearest-first tuple
    return tuple(int(x) for x in reversed(s))

if __name__ == '__main__':
    objs, edges, start = family()
    keys = list(objs)
    print('objects', len(objs), 'edges', len(edges))
    bad = collections.Counter()
    for C, p, d in objs.values():
        for s, tr in C.g.items():
            for o in tr.values():
                for a, ns in o:
                    if a in ('HALT', 'ERR'): bad[a] += 1
    print('HALT/ERR', dict(bad))
    tot = 0
    for kind, r, kb, kt in edges:
        Gb = objs[kb][0]; Gt = objs[kt][0]
        words = [lean_word(r)] if kind == 'word' else [lean_word(e) for e in ROWS[r][0]]
        starts = [(w, Gb.start, Gt.start) for w in words]
        cs = entries(Gb, Gt, starts)
        print(kind, r, keys.index(kb), '->', keys.index(kt), 'entries', None if cs is None else len(cs))
        if cs: tot += len(cs)
    print('total entries', tot)
