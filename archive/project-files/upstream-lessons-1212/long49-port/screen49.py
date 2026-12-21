# Screen open holdouts for Long49's hub-call letter laws, any in/out state, both orientations.
import json,glob,os,sys,itertools
def parse(s,mirror=False):
    T={};st="ABCDEF"
    for i,g in enumerate(s.split('_')):
        for b in (0,1):
            t=g[3*b:3*b+3]
            if t[2]=='-': T[(st[i],b)]=None
            else:
                d=1 if t[1]=='R' else -1
                T[(st[i],b)]=(int(t[0]),-d if mirror else d,t[2])
    return T
def call(T,qi,qo,pre,post,r,limit=20000):
    # tape: pre at -len(pre)..-1, head at 0 state qi reading r; exit when head reaches -len(pre)-1 in qo with post written there
    n=len(pre); tape={-n+i:c for i,c in enumerate(pre)}
    for i,c in enumerate(r): tape[i]=c
    pos,q=0,qi
    for _ in range(limit):
        if pos<0 and pos< -n+0 or pos==-n-1:
            if pos==-n-1 and q==qo and all(tape.get(-n+i,0)==post[i] for i in range(n)):
                m=max([k for k in tape if tape[k]==1]+[-1]); return [tape.get(i,0) for i in range(0,m+1)]
            return None
        t=T[(q,tape.get(pos,0))]
        if t is None: return None
        w,d,q=t; tape[pos]=w; pos+=d
    return None
W=lambda s:[int(c) for c in s]
def runk(T,qi,qo,pre,post,r,k):
    for _ in range(k):
        r=call(T,qi,qo,pre,post,r)
        if r is None: return None
    return r
def score(T,qi,qo,pre,post):
    tests=[('1',1,'0101'),('0101',1,'1101'),('1101',1,'010101'),   # x3->x4->x5->d0 x3
           ('1010'+'1',1,'1010'+'0101'[:0]+'X')]  # placeholder
    sc=0
    if runk(T,qi,qo,pre,post,W('1'),1)==W('0101'): sc+=1
    if runk(T,qi,qo,pre,post,W('0101'),1)==W('1101'): sc+=1
    if runk(T,qi,qo,pre,post,W('1101'),1)==W('010101'): sc+=1
    # t passes one call as two: t x3 -> t (x3 after 2 calls = x5)
    if runk(T,qi,qo,pre,post,W('10101'),1)==W('10101101'): sc+=1
    # digit d0 takes 1 call and holds: 01010 x3 -> 11010 x3
    if runk(T,qi,qo,pre,post,W('010101'),1)==W('110101'): sc+=1
    return sc
machines=[l.split()[-1] for l in open('/mnt/project-files/BB6_holdouts_608.txt') if l.strip()]
hits=[]
for M in machines:
    d=f'/home/user/busy-beaver-explorer/holdouts/{M}/status.json'
    dec=None
    if os.path.exists(d):
        j=json.load(open(d)); dec=j.get('decision')
    for mir in (False,True):
        T=parse(M,mir)
        for qi,qo in itertools.product("ABCDEF",repeat=2):
            s=score(T,qi,qo,[0,1],[1,0])
            if s>=4: hits.append((s,M,mir,qi,qo,dec))
for h in sorted(hits,reverse=True): print(h)
