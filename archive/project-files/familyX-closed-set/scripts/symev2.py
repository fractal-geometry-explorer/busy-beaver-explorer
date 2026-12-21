import symev, sys
sys.setrecursionlimit(1000000)
from symev import *
# measure fuel: depth of call chain
import functools
mx=[0]
orig=symev.ev
def evd(n,c,k,d=1):
    mx[0]=max(mx[0],d)
    c=list(c)
    if n==0: return c,k
    L=len(c)
    if L==0:
        if k+n<=N1 or (k>N1 and k+n<=N1+1+N2): return [],k+n
        raise Fail('tail')
    if c==[1,1,0] and k==N1: return evd(n-1,[1,1,0,0],N1+1,d+1)
    if c[:4]==[1,1,0,0]:
        r,k2=evd(2*n,c[4:],k,d+1); return [1,1,0,0]+r,k2
    if c[:7]==[1,1,0,1,1,0,0]:
        s1,k1=evd(1,c[7:],k,d+1); s2,k2=evd(1,[1,1,0]+s1,k1,d+1); return evd(n-1,[1,1,0,0]+s2,k2,d+1)
    if c[:4]==[0,1,1,0]:
        r,k2=evd(n//2,c[4:],k,d+1); return ([0,0,1,0] if n%2 else [0,1,1,0])+r,k2
    if c[:2]==[0,1]: return evd(n-1,[0,0]+c[2:],k,d+1)
    if c[:3]==[0,0,0]: return evd(n-1,[0,1,1]+c[3:],k,d+1)
    if c[:4]==[0,0,1,0]:
        r,k2=evd((n+1)//2,c[4:],k,d+1); return ([0,1,1,0] if n%2 else [0,0,1,0])+r,k2
    if c[:5]==[0,0,1,1,0]:
        r,k1=evd(1,c[5:],k,d+1); return evd(n-1,[0,1,1,0,0]+r,k1,d+1)
    if c[:7]==[0,0,1,1,1,0,0]:
        r,k1=evd(1,c[7:],k,d+1); return evd(n-1,[0,1,1,0,1,1,0]+r,k1,d+1)
    raise Fail('halt %s'%c[:12])
c,k=F,0
for r in range(4):
    c,k=evd(1,c,k); c=[0]+c
print('front ok',c==[0,0,1,1,0]+F,k==N1+1+N2,'fuel',mx[0])
# base: concrete from S4 (round 4) to round 28 with N1=N2=0
symev.N1=0; symev.N2=0
import builtins
N1g=0
def trim(c):
    while c and c[-1]==0: c=c[:-1]
    return c
mx[0]=0
c=[0,0,1,1,1]; 
# override range check: concrete mode, tail never touched
for rnd in range(4,int(sys.argv[2])):
    cc=c+[0]*int(sys.argv[1])
    try:
        c2,k=evd(1,cc,1)
    except Fail as e:
        print('fail round',rnd,e); break
    c=trim([0]+c2)
print('base fuel',mx[0],'len',len(c))
s=''.join(map(str,c)); Fs=''.join(map(str,F)); m=0
while s.startswith('00110'): s=s[5:]; m+=1
print('m',m, s.startswith(Fs), s[90:])
