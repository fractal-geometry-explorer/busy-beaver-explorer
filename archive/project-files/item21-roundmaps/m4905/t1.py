import sys, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/py')
from roundmap import nxt
import model, check
from sweepcat import cut
N=int(sys.argv[1]); STRIDE=int(sys.argv[2]) if len(sys.argv)>2 else 1; bl=[0,0,2]; bad=collections.Counter(); ok=0; labs=collections.Counter()
for r in range(N):
    if r>=30 and r%STRIDE: bl=nxt(bl); continue
    bl=nxt(bl)
    if r<30: continue
    c=[cut(x,20) for x in bl]
    s=('A',tuple(c))
    for k in range(200):
        try:
            s2,lab=model.step(s)
        except model.Stuck as e:
            bad['STUCK '+str(e)[:60]]+=1; break
        res=check.reach(s,s2)
        labs[lab]+=1
        if res[0]!='ok' and res[0]!='halt':
            bad[(lab,res[0])]+=1
            if bad[(lab,res[0])]<=2: print('FAIL',lab,s,'->',s2,res)
            break
        if s2 is None or s2[0]=='A': ok+=1; break
        s=s2
print('ok rounds',ok); print(labs); 
for k,v in bad.most_common(): print(v,k)
