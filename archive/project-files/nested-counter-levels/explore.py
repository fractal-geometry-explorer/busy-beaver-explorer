import sys, os, time, collections, pickle
P='/home/user/busy-beaver-explorer/holdouts/1RB0LD_1RC0RF_1LA1RF_0LA0RE_1LD---_0RA0RD/py'
sys.path.insert(0,P)
import cdigits as C
S=C.SPEC
N=int(float(sys.argv[1]))
last=None
for step,cells in C.direct_samples(200000):
    last=(step,cells)
st=C.parse(last[1]); T=last[0]
def cls(k): return str(k) if k<=3 else 'b'
shapes=collections.Counter(); first={}
big=collections.Counter()
t0=time.time(); nm=0
for i in range(N):
    key=' '.join(f"{sh}{cls(k)}" for sh,k in st[1])
    wk=' '.join(sh for sh,k in st[1] if sh not in 'ZOT' or k<=0)
    wk2=''.join(sh if sh in 'ZOT' else '<'+sh+'>' for sh,k in st[1])
    import re
    wk2=re.sub(r'[ZOT]+','d',wk2)
    if wk2 not in first: first[wk2]=(i,T); 
    shapes[wk2]+=1
    r=S.sweep(st,carry=C.CARRY)
    if r[0]!='ok':
        print('STOP',i,T,r[0],C.show(st)[:500]); break
    st,T=r[1],T+r[2]
    if len(S.memo)!=nm and i%1==0:
        nm=len(S.memo)
    if i%200000==0: print(i,T,len(S.memo),len(shapes),time.time()-t0,C.show(st)[:200],flush=True)
print('end',i,T,len(S.memo),C.show(st)[:600])
for k,v in sorted(shapes.items(),key=lambda kv:first[kv[0]]): print(v,first[k],k)
pickle.dump((S.memo,st,T),open('memo_%s.pkl'%C.WHICH,'wb'))
