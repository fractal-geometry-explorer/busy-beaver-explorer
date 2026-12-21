# profile leansim: rounds per direct visit, how far left the head goes (in canonical levels), classes
import sys,os,time,collections
H='/home/user/busy-beaver-explorer/holdouts/1RB1RD_1RC1RB_1LD0RA_1RA0LE_1LF0LC_---1LE/py'
sys.path.insert(0,H); sys.path.insert(0,H+'/../../../tools/py')
import leansim
from leansim import Sim,Halt,W
def parse(c):
    # canonical stack nearest-last; suffix zone with counts>=1
    n=len(c)
    if n<2 or c[-1]!=0 or not isinstance(c[-2],list) or c[-2][0]!=W: return None
    i=n-3; lv=[]
    while i>=2 and c[i]==1 and c[i-1].__class__ is int and isinstance(c[i-2],list) and c[i-2][0]==W:
        lv.append((c[i-1]==0,c[i-2][1])); i-=3
    return c[-2][1],lv,c[:i+1]
def inc(lv):
    for j,(b,n) in enumerate(lv):
        if not b: return n>=1
        if n==0: return False
    return False
s=Sim(); stats=collections.Counter(); rounds=collections.Counter(); walk=collections.Counter()
cur=None; r0=0; nrounds=0
t0=time.time()
try:
    while True:
        if s.dirR and not s.front and s.st==0:
            if cur is not None: rounds[cur]+=nrounds-r0
            s.nvisit+=1
            if s.try_jump(): stats['jump']+=1
            if True:
                p=parse(s.canon())
                if p is None: cur='noparse'
                else:
                    n0,lv,rest=p
                    if inc(lv): cur='inc_ok'
                    else:
                        k=0
                        while k<len(lv) and lv[k][0] and lv[k][1]>=1: k+=1
                        cur='fail_end' if k==len(lv) else ('fail_mid_b%d_n%d'%(int(lv[k][0]),min(lv[k][1],3)))
                        walk[cur]+=k
            stats[cur]+=1; r0=nrounds
            if time.time()-t0>float(sys.argv[1]): break
        s.step(); nrounds+=1
except Halt: print('HALT')
print('rounds',nrounds,'visits',s.nvisit)
for k in sorted(stats): print(k,stats[k],rounds[k], rounds[k]/max(1,stats[k]), walk[k]/max(1,stats[k]))
