"""twoblock.py: the round map of this machine when a second long block stands next to the main one.

Sampled as in ctxround.py (head in state B on a 1 with only 0s to its right; read leftwards from the head the tape is
a word A U^m B).  Here A may itself hold a long block: the word is  P V^k S U^m B  with k much smaller than m.  For
each shape (P, V, S, U, B) and each remainder class of (k, m) the next sample is simulated at 8 values of (k, m) and
fitted as an affine map of both counts.  Fitted maps are extrapolations checked by computation, not proofs.

    python3 twoblock.py table [N]    breadth first over shapes from the start context, at most N shapes (default 40)
    python3 twoblock.py orbit [R]    compare the table with R rounds (default 130) of the one-block class map
    python3 twoblock.py small        every two-block tape with 6 <= k <= 30, 1 <= m < 3k: run 5 rounds, count halts
    python3 twoblock.py empty        the same shapes with an empty second block (m = 0)
"""
import sys, json, collections, itertools
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---', 'py'))
import ctxround as C
M="1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---"
eng=C.Engine(M,'R','B','1',cap=2*10**9)
QM=4; KB=16
def split(A):
    p=C.parse(A,pmax=3,minrep=5)
    if p is None or len(p[1])!=3: return (A,)
    return (p[0],p[1],p[3]),p[2]
def out(word):
    o=eng.ev(word)
    if o[0]!='ok': return o[0]
    p=C.parse(o[2])
    if p is None: return 'RAW'
    A,U,m,B=p
    s=split(A)
    if len(s)==1: return ((A,),U,B),None,m
    return (s[0],U,B),s[1],m
def fit(pts,vals):
    # vals = a*x + b*y + c over pts (x,y); exact ints over the grid; returns (a,b,c) or None
    d={p:v for p,v in zip(pts,vals)}
    c=d[(0,0)]; a=d[(1,0)]-c; b=d[(0,1)]-c
    if all(a*x+b*y+c==v for (x,y),v in d.items()): return (a,b,c)
    return None
PTS=[(0,0),(1,0),(0,1),(1,1),(2,0),(0,2),(2,1),(3,5)]
def cls_param(shape,U,B,rk,rm,QK):
    P,V,S=shape
    kmax=KB+rk+QK*3
    mb=4*((4*(len(P)+3*kmax+len(S)+len(B))//3+40)//4+1)
    res=[out(P+V*(KB+rk+QK*x)+S+U*(mb+rm+QM*y)+B) for x,y in PTS]
    if any(isinstance(r,str) for r in res):
        ks={r if isinstance(r,str) else 'ok' for r in res}
        return ('HALT',) if ks=={'HALT'} else ('MIXED',str(ks))
    if len({r[0] for r in res})!=1: return ('INCONS','shape')
    sh=res[0][0]
    fm=fit(PTS,[r[2] for r in res])
    if fm is None: return ('INCONS','m')
    fk=None
    if len(sh[0])==3:
        fk=fit(PTS,[r[1] for r in res])
        if fk is None: return ('INCONS','k')
    return ('ok',sh,fk,fm,mb)
def cls_const(A,U,B,rm):
    mb=4*((4*(len(A)+len(B))//3+40)//4+1)
    pts=[(0,y) for y in range(5)]+[(0,9)]
    res=[out(A+U*(mb+rm+QM*y)+B) for x,y in pts]
    if any(isinstance(r,str) for r in res):
        ks={r if isinstance(r,str) else 'ok' for r in res}
        return ('HALT',) if ks=={'HALT'} else ('MIXED',str(ks))
    if len({r[0] for r in res})!=1: return ('INCONS','shape')
    sh=res[0][0]
    ms=[r[2] for r in res]; a=ms[1]-ms[0]
    if any(ms[i]!=ms[0]+a*pts[i][1] for i in range(6)): return ('INCONS','m')
    fk=None
    if len(sh[0])==3:
        kk=[r[1] for r in res]; ak=kk[1]-kk[0]
        if any(kk[i]!=kk[0]+ak*pts[i][1] for i in range(6)): return ('INCONS','k')
        fk=(0,ak,kk[0])
    return ('ok',sh,fk,(0,a,ms[0]),mb)
def main(limit):
    start=(('11',),'100','1')
    seen={start}; todo=collections.deque([start]); table={}; n=0
    while todo and n<limit:
        c=todo.popleft(); n+=1
        sh,U,B=c
        if len(sh)==1:
            for rm in range(QM):
                o=cls_const(sh[0],U,B,rm); table[(c,None,rm)]=o
                if o[0]=='ok' and (o[1]) not in seen: seen.add(o[1]); todo.append(o[1])
        else:
            for QK in (2,4,8,16):
                tmp={}
                for rk in range(QK):
                    for rm in range(QM):
                        tmp[(rk,rm)]=cls_param(sh,U,B,rk,rm,QK)
                if all(o[0]!='INCONS' for o in tmp.values()): break
            for (rk,rm),o in tmp.items():
                table[(c,(rk,QK),rm)]=o
                if o[0]=='ok' and o[1] not in seen: seen.add(o[1]); todo.append(o[1])
    return table,seen,todo

def nm(c):
    sh, U, B = c
    a = C.rle(sh[0]) if len(sh) == 1 else '%s [%s]^k %s' % (C.rle(sh[0]), sh[1], C.rle(sh[2]))
    return '%s | %s^m | %s' % (a, U, B)


def show(table, seen, todo):
    cnt = collections.Counter(o[0] for o in table.values())
    print('classes', len(table), dict(cnt), 'shapes', len(seen), 'not expanded', len(todo), 'simulations', eng.nsim)
    by = collections.defaultdict(list)
    for (c, rk, rm), o in table.items():
        by[c].append((rk, rm, o))
    for c, l in by.items():
        print('##', nm(c), '' if l[0][0] is None else '(k mod %d)' % l[0][0][1])
        g = collections.defaultdict(list)
        for rk, rm, o in l:
            key = (o[0],) + ((nm(o[1]), o[2], o[3][:2]) if o[0] == 'ok' else o[1:])
            g[key].append((rk[0] if rk else '-', rm))
        for key, v in g.items():
            print('   ', len(v) if len(v) > 6 else v, '->', key)


def orbit(rounds):
    table, seen, todo = main(40)
    e1 = C.Engine(M, 'R', 'B', '1')
    start, parsed, Q, qs = C.start_of(e1)
    A, U, m, B = start[1]
    used = ok = 0
    for i in range(rounds):
        o = e1.rnd(A, U, m, B)
        if o[0] == 'small':
            o2 = e1.direct(A, U, m, B)
            o = ('ok', o2[1], o2[2], o2[3], o2[4], o2[5], 0)
        if o[0] != 'ok':
            print('one-block map stops at round', i, o[:2]); break
        s = split(A)
        if len(s) == 2 and s[1] >= KB:
            c = (s[0], U, B)
            keys = [k for k in table if k[0] == c and k[1] is not None]
            if keys:
                QK = keys[0][1][1]
                t = table.get((c, (s[1] % QK, QK), m % QM))
                if t and t[0] == 'ok':
                    x = (s[1] - KB - s[1] % QK) // QK; y = (m - t[4] - m % QM) // QM
                    s2 = split(o[1])
                    got = (((s2[0], o[2], o[4]), s2[1]) if len(s2) == 2 else (((o[1],), o[2], o[4]), None)) + (o[3],)
                    pk = None if t[2] is None else t[2][0] * x + t[2][1] * y + t[2][2]
                    pred = (t[1], pk, t[3][0] * x + t[3][1] * y + t[3][2])
                    used += 1; ok += pred == got
                    if pred != got: print('round', i, 'differs', nm(c), s[1], m % QM)
        _, A, U, m, B, st, q = o
    print('rounds', rounds, 'with a two-block class', used, 'agree', ok)


SH = [('11', '100', '101', '100', '1'), ('11', '100', '101', '100', '101'), ('1', '010', '01', '010', '01'), ('1', '010', '01', '010', '1')]


def small():
    e = C.Engine(M, 'R', 'B', '1', cap=3 * 10 ** 6)
    for P, V, S, U, B in SH:
        n = 0; res = collections.Counter()
        for k in range(6, 31):
            for m in range(1, 3 * k):
                w = P + V * k + S + U * m + B; n += 1; r = 'no halt in 5 rounds'
                for _ in range(5):
                    o = e.ev(w)
                    if o[0] != 'ok':
                        r = o[0]; break
                    w = o[2]
                res[r] += 1
        print(C.rle(P), '[%s]^k' % V, S, '| %s^m |' % U, B, 'starts', n, dict(res))


def empty():
    e = C.Engine(M, 'R', 'B', '1', cap=3 * 10 ** 6)
    for P, V, S, U, B in SH:
        res = collections.Counter(e.ev(P + V * k + S + B)[0] for k in range(0, 40))
        print(C.rle(P), '[%s]^k' % V, S, '| %s^0 |' % U, B, 'k = 0..39', dict(res))


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'table'
    n = int(sys.argv[2]) if len(sys.argv) > 2 else None
    if cmd == 'table':
        show(*main(n or 40))
    elif cmd == 'orbit':
        orbit(n or 130)
    elif cmd == 'small':
        small()
    elif cmd == 'empty':
        empty()
