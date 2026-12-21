import pickle,sys,os,glob,time,hashlib
from canon import *
sys.path.insert(0,'.')
exec(open('fe2dm.py').read().split('pickle.dump')[0].replace('sys.argv[1]','FN')) if False else None
def load_fe(fn):
    L=open(fn).read().split('\n')
    q,d=map(int,L[0].split()[1:3])
    i=[k for k,x in enumerate(L) if x.startswith('L ')][0]; m=int(L[i].split()[1]); Li=[(x.split()[0],int(x.split()[1],16)) for x in L[i+1:i+1+m]]
    j=i+1+m; m2=int(L[j].split()[1]); Ri=[(x.split()[0],int(x.split()[1],16)) for x in L[j+1:j+1+m2]]
    l=[(tuple(int(ch) for ch in reversed(w)),n) for w,n in reversed(Li)]
    r=[(tuple(int(ch) for ch in w),n) for w,n in reversed(Ri)]
    return (l,r,q,'R' if d else 'L')
def h(x): return hashlib.md5(repr(x).encode()).hexdigest()[:10]
mine=[h(canon(load_fe(f))) for f in sorted(glob.glob('dumpb/b*.ck'))]
from driver2 import drive2
c=pickle.load(open('true_state.pkl','rb'))['c']
dm=[]; t0=time.time(); pend=None
while len(dm)<int(sys.argv[1]) and time.time()-t0<float(sys.argv[2]):
    res,cmds,c=drive2(c,1)
    for x in cmds:
        pass
    if cmds and cmds[-1][0]=='b': pend=c
    elif pend is not None: dm.append(h(canon(pend))); pend=None
print('dm batches',len(dm),'mine',len(mine))
j=0; matched=0
for i,x in enumerate(dm):
    if x in mine[j:]:
        jj=mine.index(x,j); matched+=1; j=jj+1
    else: print('DM batch',i,'not found in mine after',j)
print('matched',matched,'of',len(dm),'; mine index reached',j)
