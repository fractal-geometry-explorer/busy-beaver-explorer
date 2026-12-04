"""Run X's and Y's trusted phase maps together on the real orbit, exact big integers, and check at every phase that
Y's state is the partner of X's (w == P or the known '01' variant, k == n + 1). Prints progress."""
import sys,time
from couple import X, Y
N=int(sys.argv[1])
P,n=X.first_phase()[1]; xs=(P,n)
seq=Y.start(); s=[t for t in seq if t[3]==19][0]
while xs[1]!=18:
    e=X.T(xs[0],xs[1]%2); xs=(e[0],X.apply_map(xs[1],e[1]))
t0=time.time(); words=set(); i=0
for i in range(N):
    P,n=xs; w,u,q,k=s
    if k-n!=1 or not (P==w or (u=='01')): print('BREAK at phase',i,P,w,u,q,k-n); break
    words.add((P,w,u,q))
    a=X.T(P,n&1); b=Y.entry(w,u,q,k&1)
    if not isinstance(a,tuple) or len(b)!=4: print('HALT at',i,a,b); break
    xs=(a[0],(3*n+a[1])>>1); q2,w2,u2,c=b; s=(w2,u2,q2,(3*k+c)>>1)
    if i%100000==0: print(i,round(time.time()-t0),'s, bits',n.bit_length(),len(words),'joint word states',flush=True)
print('done',i+1,'phases; joint states visited',len(words),sorted(words)[:60])
