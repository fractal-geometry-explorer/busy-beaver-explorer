import sys; sys.path.insert(0,'.')
from pctl import *
def run(machine, A, rounds):
    m = Machine.parse(machine); WL, WR = {A.blank()}, {A.blank()}
    for rnd in range(rounds):
        AL, AR = Auto(A, WL), Auto(A, WR)
        start = (0, A.blank(), A.blank()); par = {start: None}; todo = deque([start]); need=set()
        while todo:
            c = todo.popleft(); st, ql, qr = c
            for x, qr2 in AR.pops(qr):
                t = m.table[st][x]
                if t is None:
                    print('round', rnd, 'HALT'); path=[]
                    while c: path.append(c); c = par[c]
                    return path[::-1]
                w, d, s2 = t
                if d == 1:
                    p = A.prepend(ql, w)
                    if p not in AL.index: need.add(('L', p)); continue
                    outs = [(s2, p, qr2)]
                else:
                    p1 = A.prepend(qr2, w)
                    if p1 not in AR.index: need.add(('R', p1)); continue
                    outs = []
                    for y, ql2 in AL.pops(ql):
                        p0 = A.prepend(p1, y)
                        if p0 not in AR.index: need.add(('R', p0)); continue
                        outs.append((s2, ql2, p0))
                for n in outs:
                    if n not in par: par[n] = c; todo.append(n)
        for side, p in need: (WL if side == 'L' else WR).add(p)
def sh(q):
    w,a,g=q; return ''.join('01#'[c] for c in w)[::1]+'/'+str(a)+','+','.join(map(str,g))
K,R,C,Mo = map(int, sys.argv[1:5])
path = run('1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA', Abs(K,R,C,Mo), 200)
print(len(path))
for c in path[-60:]:
    st,ql,qr=c; print('%-28s %s  %s'%(sh(ql)[::-1] if False else sh(ql), 'ABCDEF'[st], sh(qr)))
