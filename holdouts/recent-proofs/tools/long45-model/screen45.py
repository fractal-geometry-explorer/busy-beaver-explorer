# Which open machines run Eqv_Long45's common stack machine f (any state names, mirror, either frame encoding)?
import sys,os,random,itertools,json
def parse(s,mir):
    T={};st="ABCDEF"
    for i,g in enumerate(s.split('_')):
        for b in (0,1):
            t=g[3*b:3*b+3]
            T[(st[i],b)]=None if t[2]=='-' else (int(t[0]),(1 if t[1]=='R' else -1)*(-1 if mir else 1),t[2])
    return T
def left(b,l):
    s=[1,0 if b else 1]            # pushed bottom..top
    for n in reversed(l):
        s+= [1]+[0]*(n+1) if b else [0]+[1]*(n+1)
    return s
# config -> (leftstack (bottom..top), state, headsym-or-None(reads left top), right list)
def decode(b,c,S):
    k=c[0]
    if k=='call':
        l,r=c[1],c[2]
        return (left(b,l)+([1] if b else [0,1]), S['call'], 'R', r)
    if k=='scan':
        n,l,r=c[1],c[2],c[3]
        return (left(b,[n]+l)+([] if b else [0]), S['scan'],'R', r)
    if k=='test':
        n,l,r=c[1],c[2],c[3]
        return (left(b,[n]+l)+([] if b else [0]), S['test'],'R', r)
    if k=='ret':
        l,r=c[1],c[2]
        return (left(b,l), S['ret'],'L', ([0] if b else [0,0])+r)
def f(c):
    k=c[0]
    if k=='call':
        l,r=c[1],c[2]
        if r[0]==0: return ('ret',l,[1]+r[1:])
        if r[1]==0: return ('scan',1,l,r[2:])
        return ('test',1,l,r[2:])
    if k=='scan':
        n,l,r=c[1:]
        return ('call',[n]+l,r[1:]) if r[0]==0 else ('scan',n+1,l,r[1:])
    if k=='test':
        n,l,r=c[1:]
        if r[0]==1: return None
        return ('scan',0,[n]+l,r[2:]) if r[1]==0 else ('test',0,[n]+l,r[2:])
    l,r=c[1],c[2]
    if not l: return ('call',[],[1,0]+r)
    if l[0]==0: return ('ret',l[1:],[1,0]+r)
    if l[0]==1: return ('ret',l[1:],[0,0,0]+r)
    return ('call',[0,l[0]-2]+l[1:],r)
def tape_of(d):
    L,q,side,R=d
    tape={}
    # head: side 'R' => head at pos 0 reading R[0]; L stack occupies -1,-2,...
    if side=='R':
        for i,x in enumerate(reversed(L)): tape[-1-i]=x
        for i,x in enumerate(R): tape[i]=x
    else:  # head reads top of L at pos 0; R starts at 1
        for i,x in enumerate(reversed(L)): tape[-i]=x
        for i,x in enumerate(R): tape[1+i]=x
    return tape,0,q
def norm(tape,pos):
    return tuple(sorted((k-pos,v) for k,v in tape.items() if v==1))
def check(T,b,S,c,limit=400):
    c2=f(c); tape,pos,q=tape_of(decode(b,c,S))
    tgt=None
    if c2 is not None:
        t2,p2,q2=tape_of(decode(b,c2,S)); tgt=(norm(t2,p2),q2)
    for step in range(limit):
        tr=T[(q,tape.get(pos,0))]
        if tr is None: return c2 is None
        w,d,q=tr; tape[pos]=w; pos+=d
        if tgt and (norm(tape,pos),q)==tgt: return True
    return False
def tests(rng):
    out=[]
    for _ in range(60):
        l=[rng.randrange(4) for _ in range(rng.randrange(3))]
        r=[rng.randrange(2) for _ in range(8)]+[0]*4
        k=rng.choice(['call','scan','test','ret'])
        out.append((k,l,r) if k in('call','ret') else (k,rng.randrange(3),l,r))
    return out
rng=random.Random(1); TS=tests(rng)
LIST=sys.argv[1]; HOLD=sys.argv[2]
ms=[l.split()[-1] for l in open(LIST) if l.strip()]
def work(M):
    out=[]
    for mir in (False,True):
        T=parse(M,mir)
        for b in (False,True):
            for perm in itertools.product("ABCDEF",repeat=4):
                S=dict(zip(['call','scan','test','ret'],perm))
                if b and S['call']!=S['ret']: continue
                if not b and len(set(perm))<4: continue
                if check(T,b,S,TS[0]) and all(check(T,b,S,c) for c in TS[:8]) and all(check(T,b,S,c) for c in TS):
                    st=json.load(open(f"{HOLD}/{M}/status.json")).get('decision') if os.path.exists(f"{HOLD}/{M}/status.json") else '?'
                    out.append((M,'mirror' if mir else '', 'b=',b,S,st))
    return out
from multiprocessing import Pool
with Pool(int(sys.argv[3]) if len(sys.argv)>3 else 4) as P:
    for o in P.imap_unordered(work,ms):
        for x in o: print(*x,flush=True)
print('DONE',len(ms))
