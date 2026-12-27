"""The fourteen rules of lean/Lists.lean, checked against the machine cell by cell: 6,000 rules from blank tape, and
40 rules from each of 6,000 random pairs of lists, halts included (3 s).  usage: python3 lists.py"""
import random

TEXT = '1RB0RE_1LC0LE_---1LD_1LE1LB_1RA0LF_0RD1LA'
TM = {}
for i, w in enumerate(TEXT.split('_')):
    for b in (0, 1):
        t = w[3 * b:3 * b + 3]
        TM['ABCDEF'[i], b] = None if t == '---' else (int(t[0]), 1 if t[1] == 'R' else -1, t[2])


def hd(l): return l[0] if l else 0
def add(l,k): return [hd(l)+k]+list(l[1:])
def step(s):
    q,l,r=s
    if q=='A':
        a=hd(r); rs=r[1:]
        if a>=1: return ('A',[1]+add(l,a-1),rs)
        b=hd(rs)
        if b==0: return ('C',add(l,1),add(rs[1:],1))
        return ('E',add(l,1),[0,b-1]+rs[1:])
    m=hd(l);ls=l[1:]
    if q=='C':
        if m==0:return None
        if m==1:return ('E',ls,add(r,2))
        if m==2:return ('C',ls,add(r,3))
        if m==3:return ('E',add(ls,2),[0]+add(r,1))
        if m==4:return ('A',add(ls,1),[1]+add(r,2))
        if m==5:return ('E',add(ls,1),[0,0,0]+add(r,2))
        if m==6:return ('E',add(ls,1),[0]*5+add(r,1))
        return ('C',[m-6]+ls,[4]+add(r,1))
    if m==0:return ('A',add(ls,1),r)
    if m==1:return ('A',add(ls,1),add(r,1))
    if m==2:return ('E',add(ls,1),[0,0]+r)
    return ('A',[m-2]+ls,[1]+r)
def tape(l): return [c for m in l for c in [1]*m+[0]]
def norm(l):
    l=list(l)
    while l and l[-1]==0:l.pop()
    return l
def strip(t):
    t=list(t)
    while t and t[-1]==0:t.pop()
    return t
def conf(s):
    q,l,r=s; L,R=tape(l),tape(r)
    if q!='A': # head on first cell of l
        c=L[0] if L else 0; return (q,strip(L[1:]),strip([c]+R))
    return (q,strip(L),strip(R))
def tm(c):
    q,L,R=c; a=TM[(q,R[0] if R else 0)]
    if a is None:return None
    w,d,q=a; R=R[1:]
    if d==1:return (q,strip([w]+L),strip(R))
    return (q,strip(L[1:]),strip([L[0] if L else 0,w]+R))
def check(s,N,cap=400):
    c=conf(s);tot=0
    for _ in range(N):
        t=step(s)
        if t is None:
            assert tm(c) is None; return 'halt',tot
        g=conf(t);k=0
        while True:
            c=tm(c);k+=1
            assert c is not None,(s,t)
            if c==g:break
            assert k<5000+100*sum(s[2]),(s,t)
        tot+=k;s=t
    return 'ok',tot
if __name__=='__main__':
    print(check(('A',[],[]),6000))
    res={}
    for i in range(6000):
        random.seed(i)
        g=lambda:[random.choice([0,0,1,2,3,4,5,6,7,8,9,13,20]) for _ in range(random.randint(0,6))]
        o=check((random.choice('ACE'),g(),g()),40)
        res[o[0]]=res.get(o[0],0)+1
    print(res)
