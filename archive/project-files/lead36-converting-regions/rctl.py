"""Closed tape languages with run-folding side automata.
Each side is read from its far end toward the head by a deterministic automaton whose state is
(last K items, partial item); an item is (zeros, ones) run lengths capped; repeats of period 1 or 2 are folded.
Search: like bbtools.ctl.search, states discovered on demand."""
import sys, time
from collections import deque
M = sys.argv[1]; FL, FR, K = map(int, sys.argv[2].split(',')); Z = int(sys.argv[3]); O = int(sys.argv[4])
T = int(sys.argv[5]); S0 = int(float(sys.argv[6])) if len(sys.argv) > 6 else 0; MAXR = 200; CAP = int(float(__import__('os').environ.get('CAP','3e6')))
tab = {}
for s, part in enumerate(M.split('_')):
    for y in (0, 1):
        t = part[3*y:3*y+3]
        tab[(s, y)] = None if t[2] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
INF = 99
def norm(items):
    items = list(items)
    while True:
        n = len(items)
        # period 1
        if n >= 2 and items[-1][0] != 'R':
            a, b = items[-2], items[-1]
            if a == b:
                items[-2:] = [('R', (a,), 2)]; continue
            if a[0] == 'R' and a[1] == (b,):
                items[-2:] = [('R', a[1], min(a[2] + 1, T))]; continue
        # period 2
        if n >= 4 and all(x[0] != 'R' for x in items[-4:]) and items[-4] == items[-2] and items[-3] == items[-1] and items[-4] != items[-3]:
            items[-4:] = [('R', (items[-4], items[-3]), 2)]; continue
        if n >= 3 and items[-3][0] == 'R' and len(items[-3][1]) == 2 and items[-3][1] == (items[-2], items[-1]) and items[-1][0] != 'R' and items[-2][0] != 'R':
            r = items[-3]; items[-3:] = [('R', r[1], min(r[2] + 1, T))]; continue
        break
    return tuple(items)
def push_item(pre, suf, it, F):
    if len(pre) < F and not suf:
        p2 = norm(pre + (it,))
        if len(p2) <= F:
            return p2, ()
    return pre, norm(suf + (it,))[-K:]
def delta(st, b, F):
    # items: runs of identical 2-cell symbols (sym, count capped at O); partial = (half, cur_sym, count)
    pre, suf, part = st
    if part == 'blank':
        if b == 0: return st
        return (pre, suf, (b, None, 0))       # half pair: first cell b (pairs start at first 1)
    half, cur, n = part
    if half is None:
        return (pre, suf, (b, cur, n))
    sym = half * 2 + b
    if sym == cur:
        return (pre, suf, (None, cur, min(n + 1, O)))
    if cur is not None:
        pre, suf = push_item(pre, suf, (cur, n), F)
    return (pre, suf, (None, sym, 1))
I0 = ((), (), 'blank')
class Side:
    def __init__(s, F):
        s.F = F
        s.ids = {I0: 0}; s.sts = [I0]; s.pred = {0: [(0, 0)]}; s.dcache = {}
    def d(s, q, b):
        key = (q, b)
        r = s.dcache.get(key)
        if r is not None: return r
        st = delta(s.sts[q], b, s.F)
        r = s.ids.get(st)
        if r is None:
            r = len(s.sts); s.ids[st] = r; s.sts.append(st); s.pred[r] = []; s.new = True
        if key not in s.dcache:
            s.dcache[key] = r
            if not (q == 0 and b == 0 and r == 0):
                s.pred[r].append((q, b))
        return r
L, R = Side(FL), Side(FR)
t0 = time.time()
# real run to S0
rt = {}; rpos = 0; rst = 0
for _ in range(S0):
    y = rt.get(rpos, 0); w, dr, s2 = tab[(rst, y)]; rt[rpos] = w; rpos += dr; rst = s2
lo = min(min(rt, default=0), rpos) - 1; hi = max(max(rt, default=0), rpos) + 1
qL = 0
for i in range(lo, rpos): qL = L.d(qL, rt.get(i, 0))
qR = 0
for i in range(hi, rpos - 1, -1): qR = R.d(qR, rt.get(i, 0))
START = (rst, qL, qR)
print('start', S0, START, flush=True)
for rnd in range(MAXR):
    L.new = R.new = False
    start = START; seen = {start}; par = {start: None}; todo = deque([start]); halts = []
    while todo:
        c = todo.popleft(); s, ql, qr = c
        if len(seen) % 200000 == 0: print('   ..', len(seen), len(L.sts), len(R.sts), flush=True)
        if len(seen) > CAP:
            import random, collections
            print('CAP reached'); 
            pc = collections.Counter(st[0] for st in L.sts)
            print('distinct L prefixes', len(pc)); 
            for k,v in pc.most_common(8): print('  ', v, k)
            sc = collections.Counter(st[1] for st in L.sts); print('distinct L suffixes', len(sc))
            for k,v in sc.most_common(5): print('  ', v, k)
            rc = collections.Counter(R.sts); print('R sample', list(R.sts)[-5:])
            sys.exit(2)
        for (p, y) in list(R.pred[qr]):
            t = tab[(s, y)]
            if t is None:
                halts.append(c); continue
            w, dr, s2 = t
            outs = []
            if dr == 1:
                outs.append((s2, L.d(ql, w), p))
            else:
                r1 = R.d(p, w)
                for (pl, x) in list(L.pred[ql]):
                    outs.append((s2, pl, R.d(r1, x)))
            for n in outs:
                if n not in seen:
                    seen.add(n); par[n] = c; todo.append(n)
        if halts: break
    print(f'round {rnd}: configs {len(seen)} L {len(L.sts)} R {len(R.sts)} halts {len(halts)} t={time.time()-t0:.0f}s', flush=True)
    if halts:
        c = halts[0]; path = []
        while c is not None: path.append(c); c = par[c]
        print('HALT path length', len(path))
        path=path[::-1]
        # replay real machine
        tape=dict(rt); pos=rpos; st=rst
        def alpha(side):
            q=0
            if side=='L':
                cells=[tape.get(i,0) for i in range(min(tape,default=0)-1,pos)]
                for b in cells: q=L.d(q,b)
            else:
                cells=[tape.get(i,0) for i in range(max(tape,default=0)+1,pos-1,-1)]
                for b in cells: q=R.d(q,b)
            return q
        for k,c in enumerate(path):
            real=(st,alpha('L'),alpha('R'))
            if real!=c:
                print('diverge at',k,'real',real,'abs',c)
                for j in range(max(0,k-3),min(len(path),k+2)):
                    s_,a,b=path[j]; print('   abs',j,'ABCDEF'[s_],L.sts[a],'|',R.sts[b])
                s_,a,b=real; print('   real','ABCDEF'[s_],L.sts[a],'|',R.sts[b])
                lo=min(tape,default=0); hi=max(tape,default=0)
                print('   tape',''.join(str(tape.get(i,0)) for i in range(lo,pos)),'['+'ABCDEF'[st]+']',''.join(str(tape.get(i,0)) for i in range(pos,hi+1)))
                break
            y=tape.get(pos,0); w,dr,s2=tab[(st,y)]; tape[pos]=w; pos+=dr; st=s2
        for c in path[:12]:
            s, ql, qr = c
            print('  ', 'ABCDEF'[s], 'L', L.sts[ql], ' R', R.sts[qr])
        sys.exit(1)
    if not (L.new or R.new):
        print('CLOSED', len(seen), len(L.sts), len(R.sts))
        import pickle
        pickle.dump((M, K, Z, O, L.sts, R.sts, sorted(seen)), open(f'/tmp/c/cert_{FL}_{FR}_{K}_{Z}_{O}_{T}.pkl', 'wb'))
        sys.exit(0)
print('no closure within rounds')
