from tr import *
import re
def rl(s): return ' '.join('%s%d'%(m.group()[0],len(m.group())) for m in re.finditer(r'1+|0+',s))
seen=set()
for i,j in enumerate(J):
    j2,tp=load(i); B=j['B']; z0=j['digits'][0][1]
    for e in range(6):
        t0=dict(tp); log=[]; run(tp,B,'D',B,1,log=log)
        mx=max(x[0] for x in log)
        if mx<z0: continue
        # tape when head first reaches z0
        t=dict(t0)
        for (h,s,c) in log:
            if h>=z0: break
            t[h]=T[(s,c)][0]
        a=pr(t0,B,z0); b=pr(t,B,z0)
        if (a,b) in seen: continue
        seen.add((a,b))
        print(i,'n',j['n'],'ev',e,'len',z0-B); print('   ',rl(a)); print('   ',rl(b))
        break
