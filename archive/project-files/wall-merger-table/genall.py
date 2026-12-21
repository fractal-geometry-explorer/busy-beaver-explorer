import sys, itertools, time
sys.path.insert(0,'/home/user/w'); sys.path.insert(0,'/home/user/bbe/holdouts')
from genlean import *
NM={'1001':'w0','1001100':'w1','100110':'w2','10011':'w3','10010':'w4','0':'z'}
M=sys.argv[1]; m=Machine.parse(M); out=[]; tot=0; log=[]
for a,b in itertools.product(['1001','10010'],P):
    base=f"0^inf D> (1000)^x+6 {a} 1000 {b} (1000)^y+8"
    try:
        lean,k=theorem(m,f"merge_{NM[a]}_{NM[b]}",base+" R",
          f"Merger entry `{a} 1000 {b}`, next gap at least 8, any tape beyond: {{k}} sweeps back to the ordinary form, no halt.")
        out.append(lean.replace('{k}','')); log.append((a,b,'R',k,len(lean))); continue
    except Exception as e: pass
    for c in P:
        for tail,tn in ([(" (1000)^z+6 R",'')] if c!='10011' else [(f" (1000)^z+6 {d} (1000)^u+6 R",'_'+NM[d]) for d in P if d!='10011']):
            name=f"merge_{NM[a]}_{NM[b]}_{NM[c]}{tn}"
            try:
                lean,k=theorem(m,name,base+f" {c}"+tail,f"Merger entry `{a} 1000 {b}`, next gap at least 8, then `{c}`{tn}: back to the ordinary form, no halt.")
                out.append(lean); log.append((a,b,c+tn,k,len(lean)))
            except Exception as e: log.append((a,b,c+tn,'FAIL',type(e).__name__))
for l in log: print(*l, file=sys.stderr)
print(sum(len(x) for x in out), file=sys.stderr)
import pickle; pickle.dump(out,open(f'/home/user/w/merge_{M}.pkl','wb'))
