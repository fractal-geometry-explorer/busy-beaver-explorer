import sys, random; ARGS=sys.argv[:]; sys.argv=['x','1','0','0']; sys.path.insert(0,'.')
exec(open('/tmp/w/fl.py').read().split('random.seed')[0])
from epochmap import epoch_map
I='iooiiiiiiiiiioiii'.replace('o','a').replace('i','b')
Pt=[{'0110':'a','0010':'b','1100':'D'}[P[i:i+4]] for i in range(0,160,4)]
R={'0110':'a','0010':'b','1100':'D'}
def shape(X):
    X=X.rstrip('0'); X+='0'*((-len(X))%4)
    ts=[R.get(X[i:i+4]) for i in range(0,len(X),4)]
    if None in ts: return 'impure'
    if ''.join(ts[:40])!=''.join(Pt): return 'prefix'
    w=0; ws=[]
    for t in ts: w+= -1 if t=='D' else 1; ws.append(w)
    n=len(ts)
    return 'F max %d, e(F)=%d, I=%s'%(max(ws[:n-17]), ws[n-18], ''.join(ts[-17:]))
random.seed(int(ARGS[1])); N=int(ARGS[2]); L=int(ARGS[3]); pD=float(ARGS[4])
st={}; worst=0
for _ in range(N):
    w=-8; F=[]
    while len(F)<L or w!=0:
        if w>=1: t='D'
        elif w<=-30: t=random.choice('ab')
        else: t='D' if random.random()<pD else random.choice('ab')
        F.append(t); w+= -1 if t=='D' else 1
        if len(F)>L*3: break
    if w!=0: continue
    Y=''.join(F)+I
    f=flush(Y,300000); worst=max(worst,f or 10**9)
    try:
        _,Z=epoch_map(P+''.join(T[c] for c in Y)); r=shape(Z)
    except Halt: r='HALT'
    st[r]=st.get(r,0)+1
print(st,'worst flush',worst)
