import sys, random, canon, val
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/py')
import map as Mp
def segs(h,U):
    """map.walk instrumented: list of (pairs read i, mode before, pair value p after borrow, k, flag, term)"""
    s = bin(U)[:1:-1]; L = len(s); S=h; i=0; k=0; flag=False; borrow=False; ev=[]
    while True:
        if L-2*i<3: return None
        p=(s[2*i]=="1")+2*(s[2*i+1]=="1"); i+=1; b0=borrow
        if borrow:
            if p==0: p=3
            else: p-=1; borrow=False
        if p==3: k+=1; continue
        ev.append((i,'OQ'[S],p,k,flag,b0)); 
        if S==0:
            if p==1: return ev
            k=0
            if p==0: borrow=True
            else: S=1; flag=False
        else:
            k=0; borrow=True
            if p==0: flag=True
            else: S=0
random.seed(int(sys.argv[1]))
H=random.choice(val.HD); N=random.getrandbits(40)|(1<<40); n=int(sys.argv[2]) if len(sys.argv)>2 else 6
h=val.HD.index(H)
print(H, bin(N), Mp.walk(h,N)); print(segs(h,N))
o,r=canon.visits(H,n,N)
for s,q,suf,hd,tag,nv,V in o:
    if tag in('=','-1') or suf=='':
        print(f"{s:>7} q={q:<3} {suf:>4}/H{5+2*hd} rest{tag:<2} nV={nv} D={(1<<nv)-V if V is not None else None}")
