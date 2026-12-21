import sys
from collections import Counter
FUSE={'3.5':['c',-1,'w'],'3.6':['h1',-1,'a'],'3.7':['c',-1,'a'],'2.6':['w',-1,'a'],'2.7':['h0',-1,'a']}
REN={'2.3':'w','2.4':'h0','3.3':'h1'}
def to_units(toks):
    """toks with explicit W runs; returns (leftend list, units list [u0, r0, u1, r1, ...], end) or None"""
    out=[]
    for t in toks:
        if t[0]=='W': out.append(int(t[1:])); continue
        t=REN.get(t,t)
        if t in FUSE:
            out+=FUSE[t]
        else: out.append(t)
    # merge consecutive ints? fused gives int -1 between, plus neighbours W0 => sums
    res=[]
    for x in out:
        if isinstance(x,int) and res and isinstance(res[-1],int): res[-1]+=x
        else: res.append(x)
    return res
STEP={'a':'b','b':'c','c':'d','d':'a'}
def upass(u):
    """u: [leftstuff..., X, r, X, r, ..., X, r?, END]"""
    u=list(u); end=u[-1]
    if end not in ('1.0','3.0'): return None
    u[-1]='3.0' if end=='1.0' else '1.0'
    # run before end
    i=len(u)-2
    if isinstance(u[i],int):
        if end=='3.0': u[i]+=1
        i-=1
    carry=True
    while carry:
        if i<0: return None
        X=u[i]
        if X=='w': i-=1; 
        elif X=='h1': u[i]='h0'; i-=1
        elif X=='h0': u[i]='h1'; carry=False
        elif X in STEP:
            r = u[i+1] if i+1<len(u) and isinstance(u[i+1],int) else None
            if X=='c' and r==-1 and i+2<len(u) and u[i+2]=='w':
                u[i:i+3]=['w',0,'b']; i-=1; continue   # wall jumps left, carry on
            u[i]=STEP[X]
            if X=='b':
                if r is None: return None
                u[i+1]-=1
                if u[i+1]<-1: return None
            if X=='a':
                if i-1>=0 and isinstance(u[i-1],int): u[i-1]+=1
                else: return None
            carry = X in 'da'
            i-=1
        elif isinstance(X,int): i-=1
        else: return None
    return u
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
from pass_rules import tokens
def addw0(t):
    out=[]
    for x in t:
        if out and out[-1][0]!='W' and x[0]!='W': out.append('W0')
        out.append(x)
    return out
lines=[(int(l.split()[0]),to_units(addw0(l.split()[1:]))) for l in open('m1_tok.txt')]
ok=0; bad=[]
for (s0,x),(s1,y) in zip(lines,lines[1:]):
    p=upass(x)
    if p==y: ok+=1
    else: bad.append((s0,x,y,p))
print('ok',ok,'bad',len(bad))
for s0,x,y,p in bad:
    if s0<200000: continue
    i=0
    while i<min(len(x),len(y)) and x[i]==y[i]: i+=1
    print(s0, p is None, x[max(0,i-4):i+8],'->',y[max(0,i-4):i+8])
