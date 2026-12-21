# NGramCPS (efficient) on the abstract stack system of 1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC
import sys
from collections import defaultdict
n=int(sys.argv[1]); V=int(sys.argv[2])
B='#'
def cap(v): return v if v<V else ('E' if v%2==0 else 'O')
def add(x,k):
    if isinstance(x,int): return cap(x+k)
    return x if k%2==0 else ('O' if x=='E' else 'E')
def sub2(x):
    if isinstance(x,int): return [x-2]
    par=0 if x=='E' else 1
    return [x]+[v for v in (V-2,V-1) if v>=0 and v%2==par]
def ge(x,k): return (not isinstance(x,int)) or x>=k
LG=set(); RG=set(); S=set(); work=[]
LX=defaultdict(set); RX=defaultdict(set)   # prefix -> extensions
waitL=defaultdict(set); waitR=defaultdict(set)
cur=[None]
def addcfg(c):
    if c not in S: S.add(c); work.append(c)
def addL(g):
    if g not in LG:
        LG.add(g); LX[g[:-1]].add(g[-1]); work.extend(waitL[g[:-1]])
def addR(g):
    if g not in RG:
        RG.add(g); RX[g[:-1]].add(g[-1]); work.extend(waitR[g[:-1]])
def popL(l):
    rest=l[1:]
    if rest and rest[-1]==B: return [rest+(B,)]
    waitL[rest].add(cur[0])
    return [rest+(y,) for y in list(LX[rest])]
def popR(r):
    rest=r[1:]; waitR[rest].add(cur[0])
    return [rest+(y,) for y in list(RX[rest])]
def pushL(l,x): t=(x,)+l[:-1]; addL(t); return t
def pushR(r,x): t=(x,)+r[:-1]; addR(t); return t
def setL(l,x): t=(x,)+l[1:]; addL(t); return t
def setR(r,x): t=(x,)+r[1:]; addR(t); return t
def incL(l): return setL(l,add(l[0],1)) if l[0]!=B else pushL(l,0)
def succ(c):
    mode,l,r=c; out=[]
    if mode=='BR':
        t=r[0]
        if ge(t,2):
            for u in sub2(t): out.append(('FL',l,pushR(setR(r,u),1)))
            return out
        if t==1:
            for r1 in popR(r):
                u=r1[0]
                for r2 in popR(r1): out.append(('BR',pushL(l,add(u,1)),r2))
            return out
        for r1 in popR(r):
            if ge(r1[0],1): out.append(('EL',incL(l),r1)); continue
            for r2 in popR(r1):
                if ge(r2[0],1): return 'HALT-BR '+str(c)+' via '+str(r2)
                for r3 in popR(r2): out.append(('FL',incL(l),pushR(r3,1)))
        return out
    cc=r[0]
    if not ge(cc,1): return 'BADTOP '+str(c)
    a=l[0]
    if mode=='FL':
        if a==B: return [('BR',pushL(l,cc),r1) for r1 in popR(r)]
        if a==0: return 'HALT-FL '+str(c)
        if a==1: return [('FL',l1,setR(r,add(cc,3))) for l1 in popL(l)]
        r1=setR(r,add(cc,2))
        return [('EL',setL(l,a2),r1) for a2 in sub2(a)]
    if a==B: return [('BR',pushL(l,add(cc,1)),r1) for r1 in popR(r)]
    if a==0 or a==1: return [('FL',l1,pushR(r,1 if a==0 else 2)) for l1 in popL(l)]
    return [('EL',setL(l,a2),pushR(r,1)) for a2 in sub2(a)]
Linit=[1]+[B]*n; Minit=[1,3]+[0]*(n+2)
for i in range(len(Linit)-n+1): addL(tuple(Linit[i:i+n]))
for i in range(len(Minit)-n+1): addR(tuple(Minit[i:i+n]))
addcfg(('EL',tuple(Linit[:n]),tuple(Minit[:n])))
while work:
    c=work.pop(); cur[0]=c; res=succ(c)
    if isinstance(res,str): print('FAIL n=%d V=%d'%(n,V),res,'|S|',len(S),'LG',len(LG),'RG',len(RG)); sys.exit(1)
    for d in res: addcfg(d)
print('CLOSED n=%d V=%d |S|=%d LG=%d RG=%d'%(n,V,len(S),len(LG),len(RG)))
