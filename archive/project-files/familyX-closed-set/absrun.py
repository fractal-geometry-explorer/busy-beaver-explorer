# Abstract run: tape = core cells (exact) + body (abstract: BLANK, or B = any word over D=1100, o=0110, i=0010, then blank).
import sys
sys.setrecursionlimit(100000)
TOK={'D':[1,1,0,0],'o':[0,1,1,0],'i':[0,0,1,0]}
class Expand(Exception): pass
class Forbidden(Exception): pass
class St:
    def __init__(s,core,body): s.c=list(core); s.body=body   # body in {'BLANK','B'}
    def key(s): return (''.join(map(str,s.c)),s.body)
def g(s,i):
    if i<len(s.c): return s.c[i]
    if s.body=='BLANK': return 0
    raise Expand
def at(s,i,w): return all(g(s,i+k)==w[k] for k in range(len(w)))
def put(s,i,w):
    if i+len(w)>len(s.c):
        assert s.body=='BLANK'
        s.c.extend([0]*(i+len(w)-len(s.c)))
    s.c[i:i+len(w)]=w
def V(s,i,n):
    while n>0:
        if i>=len(s.c) and s.body=='B':
            if i==len(s.c): return          # visits of a body word: result is again a body word
            raise Expand
        if i>=len(s.c) and s.body=='BLANK':
            if i==len(s.c): s.body='B'; return
        if g(s,i)==1:
            if at(s,i,[1,1,0,0]): i+=4; n*=2; continue
            if at(s,i,[1,1,0,1,1,0,0]):
                V(s,i+7,1); put(s,i,[1,1,0,0,1,1,0]); V(s,i+4,1); n-=1; continue
            raise Forbidden(i)
        if g(s,i+1)==1:
            if at(s,i,[0,1,1,0]) and n>=2:
                k=n//2; r=n%2; put(s,i,[0,0,1,0] if r else [0,1,1,0]); i+=4; n=k; continue
            put(s,i,[0,0]); n-=1; continue
        if g(s,i+2)==0: put(s,i,[0,1,1]); n-=1; continue
        if g(s,i+3)==0:
            k=(n+1)//2; r=n%2; put(s,i,[0,1,1,0] if r else [0,0,1,0]); i+=4; n=k; continue
        if at(s,i,[0,0,1,1,0]): put(s,i,[0,1,1,0,0]); V(s,i+5,1); n-=1; continue
        if at(s,i,[0,0,1,1,1,0,0]): put(s,i,[0,1,1,0,1,1,0]); V(s,i+7,1); n-=1; continue
        raise Forbidden(i)
def normalize(s):
    # strip leading 00110 words, absorb trailing whole tokens into the body
    m=0
    while s.c[:5]==[0,0,1,1,0]: s.c=s.c[5:]; m+=1
    if s.body=='BLANK':
        while s.c and s.c[-1]==0: s.c.pop()
        # a BLANK body with trailing tokens: absorb only if we choose to treat as B (over-approx)
    # absorb trailing whole tokens, but keep MARGIN tokens after the last cell that is not part of a token run
    # parse tokens from the end
    j=len(s.c); n=0
    while j>=4 and s.c[j-4:j] in (TOK['D'],TOK['o'],TOK['i']): j-=4; n+=1
    drop=max(0,n-MARGIN)
    if drop:
        s.c=s.c[:len(s.c)-4*drop]; s.body='B'
    return m
MARGIN=int(sys.argv[2]); MAXEXP=200
def round_(s0):
    """all abstract successors of one round"""
    todo=[s0]; out=[]; nexp=0
    while todo:
        s=todo.pop(); t=St(s.c,s.body)
        if len(s.c)>len(s0.c)+4*MAXEXP: raise Forbidden('expansion runs away from core of length %d'%len(s0.c))
        try:
            V(t,0,1); t.c.insert(0,0); normalize(t); out.append(t)
        except Expand:
            for tk in 'Doi':
                todo.append(St(s.c+TOK[tk],'B'))
            todo.append(St(s.c,'BLANK'))
    return out
sys.path.insert(0,'/home/user/bbe/holdouts/1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/py')
import vx
x=vx.VX(vx.M1); x.start()
while x.round_no<int(sys.argv[3]): x.round()
start=St(x.t,'BLANK'); normalize(start)
CUT=int(sys.argv[4])
start.c=start.c[:CUT]
while len(start.c)%1: pass
start.body='B'
print('start core', ''.join(map(str,start.c)))
seen={start.key():None}; frontier=[start]; rounds=0
try:
    while frontier and rounds<int(sys.argv[1]):
        nf=[]
        for s in frontier:
            for t in round_(s):
                if t.key() not in seen: seen[t.key()]=s.key(); nf.append(t)
        frontier=nf; rounds+=1
        print(rounds, 'new', [k for k in [f.key() for f in frontier]][:2] if len(frontier)<3 else '', 'new', len(frontier), 'total', len(seen), 'max core', max((len(k[0]) for k in seen),default=0), flush=True)
    print('CLOSED' if not frontier else 'not closed yet', len(seen))
except Forbidden as f:
    print('FORBIDDEN', f)
import pickle; pickle.dump(seen,open('seen.pkl','wb'))
