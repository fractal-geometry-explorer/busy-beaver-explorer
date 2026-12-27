"""Check haltside.cpp with a separate program.

Repeats the closure in Python for every row of holdouts/HALT_SIDE.md (same sides, same number of situations), then runs it on
random 4-state machines that halt after 7 to 120 steps: a machine that passes must halt on untouched tape on a side the
closure names.

usage: python3 tools/haltside/check.py [RANDOM_MACHINES]        (default 1500; about 10 seconds)
"""
import os,random,re,sys
def closure(tm,n,cap=400000):
    """(sides, situations (left, state, head, right), words farther out as {first n-1 cells: last cells}), None or 'cap'."""
    ns=len(tm.split('_'));T={}
    for q,s in enumerate(tm.split('_')):
        for b in (0,1):
            t=s[3*b:3*b+3];T[q,b]=None if t[2]=='-' or t=='---' else (t[0],t[1],ord(t[2])-65)
    B='_'*n;G=[{B},{B}];start=(B,0,'_',B)
    # iterate to a fixpoint: configurations (left nearest first, state, head, right nearest first)
    S={start};front=[start];sides=set();ext=[{},{}]
    def addg(i,w):
        if w in G[i] and w!=B:return False
        new=w[-1] not in ext[i].setdefault(w[:-1],set());ext[i][w[:-1]].add(w[-1]);G[i].add(w);return new
    addg(0,B);addg(1,B);wait=[{},{}]
    while front:
        l,q,h,r=front.pop()
        t=T[q,int(h=='1')]
        if t is None:
            if h=='_' and r==B:sides.add('R')
            elif h=='_' and l==B:sides.add('L')
            else:return None
            continue
        w,d,p=t
        if d=='R':
            i,key=1,r[1:];mk=lambda y,l=l,r=r,w=w,p=p:((w+l)[:n],p,r[0],r[1:]+y);g=(0,l)
        else:
            i,key=0,l[1:];mk=lambda y,l=l,r=r,w=w,p=p:(l[1:]+y,p,l[0],(w+r)[:n]);g=(1,r)
        out=[]
        if addg(*g):out+=[f(g[1][-1]) for f in wait[g[0]].get(g[1][:-1],[])]
        wait[i].setdefault(key,[]).append(mk);out+=[mk(y) for y in ext[i].get(key,())]
        for c in out:
            if c not in S:S.add(c);front.append(c)
        if len(S)>cap:return 'cap'
    return ''.join(sorted(sides)),S,ext


def check(tm, n, cap=400000):
    r = closure(tm, n, cap)
    return r if r in (None, 'cap') else (r[0], len(r[1]))


def halt_side(tm,lim=2000):
    T=tm.split('_');t={};x=q=lo=hi=0;hi=-1;seen=set()
    for i in range(lim):
        s=T[q][3*t.get(x,0):][:3]
        if s=='---':
            return i,('V' if x in seen else ('R' if not seen or x>max(seen) else 'L'))
        seen.add(x);t[x]=int(s[0]);x+=1 if s[1]=='R' else -1;q=ord(s[2])-65
    return None
if __name__ == '__main__':
    table = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'holdouts', 'HALT_SIDE.md')
    rows = re.findall(r'^\| `([^`]+)` \| (R|L|L, R) \| (\d+) \| ([\d,]+) \|', open(table).read(), re.M)
    bad = sum(check(m, int(n)) != (side.replace(', ', ''), int(size.replace(',', ''))) for m, side, n, size in rows)
    print(len(rows), 'machines in the table,', bad, 'differ')
    rnd, want, tested, passed, wrong = random.Random(1), int((sys.argv + ['1500'])[1]), 0, 0, 0
    while tested < want:
        cells = [rnd.choice('01') + rnd.choice('LR') + rnd.choice('ABCD') for _ in range(8)]
        cells[rnd.randrange(1, 8)] = '---'
        tm = '_'.join(cells[2 * i] + cells[2 * i + 1] for i in range(4))
        h = halt_side(tm, 120)
        if h is None or h[0] < 7:
            continue
        tested += 1
        r = check(tm, 1 + tested % 4, 3000)
        if r in (None, 'cap'):
            continue
        passed += 1
        wrong += h[1] not in r[0]
    print(tested, 'random halting machines,', passed, 'pass,', wrong, 'contradictions')
    sys.exit(bool(bad or wrong or not rows))
