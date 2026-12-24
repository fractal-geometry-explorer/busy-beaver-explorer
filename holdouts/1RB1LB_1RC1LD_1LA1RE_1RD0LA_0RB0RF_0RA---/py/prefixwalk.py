"""prefixwalk.py: learn the map of a run as a walk on prefixes of one huge block, and check it.

Setting = MACHINE K SIDE STATES: block size of the simulator, the end of the tape to watch (L or R), and the states in
which a turn on the first blank cell counts as a stage.  The tape at a stage is read from the head inwards and written
as  prefix  w^M  tail, w^M its longest periodic block.  For large M the next stage depends only on (state, prefix, w,
tail) and M modulo a small power of 2, and M goes to an affine map of M; each such class is measured on two values of M
of 600 digits, and the modulus is the denominator of the slope.

    python3 prefixwalk.py stages  SETTING [N]        the first N stages of the run from blank tape
    python3 prefixwalk.py reload  SETTING [N]        sampler test: every stage reloaded from its code gives the next
    python3 prefixwalk.py search  SETTING SECONDS    breadth first over prefixes with every remainder; halting classes;
                                                     how prefixes grow against the main block
    python3 prefixwalk.py orbit   SETTING DIGITS     the run from blank tape compared with the learned map at each stage
    python3 prefixwalk.py iterate SETTING DIGITS     the map alone, from a stage of the run, until M has DIGITS digits
    python3 prefixwalk.py lists   [N]                (machine of this folder) the list form: closed formulas for one and
                                                     two blocks against direct simulation, blocks up to N (default 40)

The simulator is tools/py/bbtools/rleaccel_rec.py (every jump proved before use).  Trusted computation; the maps are
measured and tested, not proved.
"""
import collections, math, os, sys, time

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..')
sys.path.insert(0, os.path.join(ROOT, 'tools', 'py', 'bbtools'))
from fractions import Fraction
import rleaccel as R, rleaccel_rec as RR

sys.set_int_max_str_digits(0)
TOP = 8     # classes of M modulo at most 2^TOP


def mirror(m): return m.replace('L','x').replace('R','L').replace('x','R')
def prim(w):
    for p in range(1,len(w)+1):
        if len(w)%p==0 and w[:p]*(len(w)//p)==w: return w[:p]
def canon(seq,thr=60):
    """seq near->far of (string,count) -> tuple of str / (word,count)"""
    # items: ['lit',s] or ['run',w,len]
    it=[]
    def lit(s):
        if not s: return
        if it and it[-1][0]=='lit': it[-1][1]+=s
        else: it.append(['lit',s])
    for s,c in seq:
        if len(s)*c<thr: lit(s*c)
        else: it.append(['run',prim(s),len(s)*c])
    out=[]; i=0
    # extend runs backwards into previous literals, forwards into next literals
    j=0
    while j<len(it):
        if it[j][0]=='run':
            w,L=it[j][1],it[j][2];p=len(w)
            if out and out[-1][0]=='lit':
                s=out[-1][1];k=0
                while k<len(s) and s[-1-k]==w[(p-1-k)%p]: k+=1
                if k:
                    out[-1][1]=s[:-k]
                    if not out[-1][1]: out.pop()
                    r=k%p; w=w[p-r:]+w[:p-r] if r else w; L+=k
            while j+1<len(it):
                e=w[L%p:]+w[:L%p]
                if it[j+1][0]=='lit':
                    s=it[j+1][1];k=0
                    while k<len(s) and s[k]==e[k%p]: k+=1
                    L+=k; it[j+1][1]=s[k:]
                    if not it[j+1][1]: del it[j+1]; continue
                    break
                w2,L2=it[j+1][1],it[j+1][2]
                if len(w2)==p and w2==e: L+=L2; del it[j+1]; continue
                break
            r=L%p
            if out and out[-1][0]=='run' : pass
            out.append(['run',w,L//p])
            if r:
                t=w[:r]
                if j+1<len(it) and it[j+1][0]=='lit': it[j+1][1]=t+it[j+1][1]
                else: it.insert(j+1,['lit',t])
        else:
            if out and out[-1][0]=='lit': out[-1][1]+=it[j][1]
            else: out.append(list(it[j]))
        j+=1
    res=[x[1] if x[0]=='lit' else (x[1],x[2]) for x in out]
    if res and isinstance(res[-1],str): 
        res[-1]=res[-1].rstrip('0')
        if not res[-1]: res.pop()
    return tuple(res)
class Edge:
    def __init__(s,m,K=6,state='A',load=None,states='ABCDEF',thr=60):
        s.s=RR.RecSim(m,K,affine="off",collatz=False,max_level=4); s.K=K; s.s.q=ord(state)-65; s.states=states; s.thr=thr; s.buf=[]; s.first=False
        if load: s.load(*load); s.first=True
    def load(s,q,code):
        K=s.K; bl=[]; buf=''
        for x in code:
            if isinstance(x,str): 
                buf+=x
            else:
                w,c=x
                if c*len(w)<4*K: buf+=w*c
                else:
                    assert K%len(w)==0
                    L=len(w)*c; W=w*(K//len(w))
                    r=(-len(buf))%K; buf+=(W*2)[:r]; L-=r
                    while len(buf)>=K: bl.append((buf[:K],1)); buf=buf[K:]
                    k=r%len(w); X=(W*2)[k:k+K]
                    bl.append((X,L//K)); buf=X[:L%K]
            while len(buf)>=K: bl.append((buf[:K],1)); buf=buf[K:]
        if buf: bl.append((buf.ljust(K,'0'),1))
        st=[[0,R.INF]]
        for b,c in reversed(bl):
            v=int(b[::-1],2)
            if st[-1][0]==v:
                if st[-1][1]!=R.INF: st[-1][1]+=c
            else: st.append([v,c])
        s.s.L=st; s.s.R=[[0,R.INF]]; s.s.q=ord(q)-65; s.s.d=1
    def next(s,cap=10**6):
        sm=s.s;K=s.K;n0=sm.nmacro
        while not s.buf:
            if sm.d==1 and (len(sm.R)==1 or (len(sm.R)==2 and sm.R[-1][1]==1)):
                cells=[0]*K if len(sm.R)==1 else [int(x) for x in format(sm.R[-1][0],'0%db'%K)]
                p=0;q=sm.q
                for _ in range(400):
                    if p<0 or p>=K: break
                    t=sm.mm.T[(q,cells[p])]
                    if cells[p]==0 and not any(cells[p:]) and chr(65+q) in s.states and (t is None or t[1]==-1):
                        if s.first: s.first=False
                        else:
                            near=''.join(map(str,cells[:p][::-1]))
                            s.buf.append((chr(65+q),canon([(near,1)]+[(format(v,'0%db'%K)[::-1],c) for v,c in reversed(sm.L[1:])],s.thr)))
                    if t is None: break
                    cells[p]=t[0];p+=t[1];q=t[2]
            sm.run(sm.nmacro+1)
            if sm.halted: s.buf.append(('HALT',None))
            elif getattr(sm,'infinite',False): s.buf.append(('INF',None))
            elif sm.nmacro-n0>cap: s.buf.append(('CAP',None))
        return s.buf.pop(0)
def big(e):
    r=[(x[1]*len(x[0]),i) for i,x in enumerate(e[1]) if not isinstance(x,str)]
    return max(r)[1] if r else None
def show(e,n=1000):
    return e[0]+'> '+' '.join(x if isinstance(x,str) else '(%s)^%s'%(x[0],x[1] if x[1]<10**12 else '~%d'%len(str(x[1]))) for x in e[1])[:n]


class Walk:
    def __init__(s, m, K, side, st, digits=600):
        s.name = m; s.m = mirror(m) if side == 'L' else m; s.K = K; s.st = st; s.B = 10 ** digits * 2 ** TOP; s.memo = {}

    def key(s, e):
        i = big(e)
        if i is None:
            return None
        c = e[1]
        return (e[0], c[:i], c[i][0], c[i + 1:]), c[i][1]

    def nxt(s, k, M, cap=20000):
        e = (k[0], k[1] + ((k[2], M),) + k[3]); r = Edge(s.m, s.K, load=e); again = False
        while True:
            last, e = e, r.next(cap)
            if e[0] == 'CAP' and not again:           # no useful rule: start afresh from the last turn
                r = Edge(s.m, s.K, load=last); again = True; e = last
                continue
            if e[1] is None:
                return e[0], None
            again = False
            if e[0] in s.st:
                return s.key(e) or ('SMALL', None)

    def measure(s, k, r):
        """class of M = r mod 2^d: (d, r mod 2^d, next key, p, b) with M' = (p M + b) / 2^d; d is read off the slope"""
        x0 = s.B + r; a, x = s.nxt(k, x0); a2, y = s.nxt(k, x0 + 2 * s.B)
        if x is None:
            return (TOP, r % 2 ** TOP, a, 0, 0)
        if a != a2:
            return (TOP, r % 2 ** TOP, 'UNSTABLE', 0, 0)
        f = Fraction(y - x, 2 * s.B); d = f.denominator.bit_length() - 1
        assert f.denominator == 1 << d and d <= TOP, (k, f)
        return (d, r % 2 ** d, a, f.numerator, (x << d) - f.numerator * x0)

    def cls(s, k, M):
        t = s.memo.setdefault(k, {})
        for d in range(TOP + 1):
            c = t.get((d, M % 2 ** d))
            if c:
                return c
        c = s.measure(k, M % 2 ** TOP); t[c[0], c[1]] = c
        return c

    def classes(s, k):
        """all classes of M for one prefix"""
        r = 0; out = {}
        while True:
            r = next((x for x in range(2 ** TOP) if not any((d, x % 2 ** d) in out for d in range(TOP + 1))), None) if out else 0
            if r is None:
                return list(out.values())
            c = s.cls(k, r); out[c[0], c[1]] = c

    def size(s, k):
        return sum(len(x) if isinstance(x, str) else len(x[0]) * x[1] for x in k[1] + k[3])


def word(k):
    f = lambda c: ' '.join(x if isinstance(x, str) else '(%s)^%d' % x for x in c) or '.'
    return '%s> %s [%s] %s' % (k[0], f(k[1]), k[2], f(k[3]))


def first(W):
    r = Edge(W.m, W.K)
    while True:
        e = r.next()
        z = W.key(e) if e[0] in W.st and e[1] else None
        if z and z[1] > 3000:
            return z


def search(W, secs):
    k0 = first(W)[0]; q = [k0]; g = {k0: 0.0}; bad = collections.Counter(); t = time.time(); i = ncl = 0; new = collections.Counter()
    while i < len(q) and time.time() - t < secs:
        k = q[i]; i += 1; c = 0
        for d, r, a, p, b in W.classes(k):
            ncl += 1
            if isinstance(a, str):
                bad[a] += 1
                if bad[a] <= 3:
                    print(a, 'at', word(k), 'M mod', 2 ** d, '=', r)
                continue
            if a not in g:
                g[a] = 1e99; q.append(a); c += 1
        new[c] += 1
    ch = True
    while ch:                         # least growth of M on a path to each prefix
        ch = False
        for k in q[:i]:
            for d, r, a, p, b in W.memo[k].values():
                if not isinstance(a, str) and g[k] + math.log10(p / 2 ** d) < g[a] - 1e-9:
                    g[a] = g[k] + math.log10(p / 2 ** d); ch = True
    s0 = W.size(k0)
    print('prefixes expanded', i, 'classes', ncl, 'found', len(q), '; special classes', dict(bad), '; new prefixes per prefix', dict(new))
    for lo in (30, 100, 1000, 10 ** 4, 10 ** 5, 10 ** 6):
        z = [(W.size(k) / 10 ** min(g[k], 300), W.size(k)) for k in q if lo <= W.size(k) < 10 * lo and g[k] < 1e9]
        if z:
            print('  %d prefixes of %d to %d cells: length / growth of M at most %.2f' % (len(z), lo, 10 * lo, max(z)[0]))


def orbit(W, digits):
    r = Edge(W.m, W.K); lim = 10 ** digits; n = used = bad = skip = 0; prev = None; seen = set(); longest = 0; t = time.time(); M = restarts = 0
    last = None; again = False
    while M < lim:
        e = r.next(3000)
        if e[0] == 'CAP' and last and not again:      # no useful rule: start afresh from the last stage
            r = Edge(W.m, W.K, load=last); again = True; restarts += 1
            continue
        if e[1] is None:
            print('stopped:', e[0], 'after', n, 'stages'); return
        last = e; again = False
        if e[0] not in W.st:
            continue
        n += 1; z = W.key(e)
        if prev is not None:
            used += 1; bad += z != prev
        prev = None
        if z is None:
            continue
        k, M = z; s = W.size(k); seen.add(k); longest = max(longest, s)
        if M > 2 * s + 100 and s < 10 ** 300:
            d, _, a, p, b = W.cls(k, M)
            if not isinstance(a, str):
                prev = (a, (p * M + b) >> d)
        else:
            skip += 1
    print('%s: %d stages, compared with the map %d, differences %d, not compared (small) %d; main block %d digits; '
          'prefixes met %d, longest %d cells; restarts %d; %d seconds' % (W.name, n, used, bad, skip, len(str(M)), len(seen), longest, restarts, time.time() - t))


def iterate(W, digits):
    k, M = first(W); lim = 10 ** digits; n = 0; longest = 0; at = 0; t = time.time()
    while M < lim:
        s = W.size(k)
        if s > longest:
            longest = s; at = len(str(M))
        if M <= 2 * s + 100:
            print('main block no longer large'); return
        d, _, a, p, b = W.cls(k, M)
        if isinstance(a, str):
            print('stopped:', a, 'after', n, 'stages at', word(k)); return
        k = a; M = (p * M + b) >> d; n += 1
    print('%s: map iterated for %d stages, main block %d digits, no halting class; prefixes %d, longest %d cells (when the main '
          'block had %d digits); %d seconds' % (W.name, n, digits, len(W.memo), longest, at, time.time() - t))


LISTM = '1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---'


def enc(L, start='A'):
    """list [n1, ..., nk] -> tape read from the head: runs of 1s 2^n1 1 1 2^n2 1 1 ... 2^nk 1, single 0s between"""
    r = []
    for i, n in enumerate(L):
        r += [2] * n + ([1, 1] if i < len(L) - 1 else [1])
    return ''.join('0' + '1' * x for x in r) if start == 'A' else ''.join('1' * x + '0' for x in [1] + [2] + [1] + r)[:-1]


def turn(m, q, s, cap=10 ** 7):
    """direct simulation from tape s (read from the head, which is on the blank right of it) to the next turn"""
    T = R.parse(m); t = [0] * 50 + [int(c) for c in reversed(s)] + [0]; p = len(t) - 1; q = ord(q) - 65; go = False
    for _ in range(cap):
        if p == len(t) - 1 and t[p] == 0 and T[q, 0] and T[q, 0][1] == -1:
            if go:
                return chr(65 + q), ''.join(map(str, reversed(t[:-1]))).rstrip('0')
            go = True
        x = T[q, t[p]]
        if x is None:
            return 'HALT', None
        t[p] = x[0]; p += x[1]; q = x[2]
        if p < 0:
            t = [0] * 500 + t; p += 500
        if p == len(t):
            t.append(0)
    return 'CAP', None


def rule(L):
    """closed form of one round on lists of one or two blocks: (state, list); state B carries an extra 1 2 1 at the head"""
    if len(L) == 1:
        n = L[0]
        return ('A', [(3 * n + 14) // 2]) if n % 2 == 0 else ('B', [(3 * n + 9) // 2])
    a, b = L
    if b % 2:
        return ('A', [(3 * a + 3) // 2, (3 * b - a + 10) // 2]) if a % 2 else ('B', [(3 * a - 2) // 2, (3 * b - a + 11) // 2])
    return None


def lists(N):
    m = mirror(LISTM); n = bad = 0
    P = [[a] for a in range(4, 4 * N)] + [[a, b] for a in range(2, N) for b in range(5, 2 * N, 2) if 3 * b > a + 6]
    for L in P:
        q, s = turn(m, 'A', enc(L)); w = rule(L); n += 1
        if (q, s) != (w[0], enc(w[1], w[0])):
            bad += 1
            if bad < 5:
                print('differs', L, w, q, s)
    print('lists', n, 'differences', bad)


def main(a):
    if a[0] == 'lists':
        return lists(int(a[1]) if len(a) > 1 else 40)
    W = Walk(a[1], int(a[2]), a[3], a[4]); x = a[5] if len(a) > 5 else None
    if a[0] == 'stages':
        r = Edge(W.m, W.K)
        for _ in range(int(x or 40)):
            print(show(r.next(), 300))
    elif a[0] == 'reload':
        r = Edge(W.m, W.K); prev = None; bad = 0; n = int(x or 200)
        for _ in range(n):
            e = r.next(); bad += bool(prev and Edge(W.m, W.K, load=prev).next() != e); prev = e if e[1] else None
        print('stages', n, 'differences', bad)
    elif a[0] == 'search':
        search(W, float(x))
    elif a[0] == 'orbit':
        orbit(W, int(x))
    elif a[0] == 'iterate':
        iterate(W, int(x))


if __name__ == '__main__':
    main(sys.argv[1:])
