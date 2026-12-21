import sys,itertools,time,json
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/py')
import phasemap as P
out=open(sys.argv[3],'w'); t0=time.time()
for n,t,K,Z,w,c in P.phases():
    r=[(a,len(list(g))) for a,g in itertools.groupby(w)]
    out.write(json.dumps({"n":n,"c":c,"runs":r})+"\n"); out.flush()
    if n>=int(sys.argv[1]) or time.time()-t0>float(sys.argv[2]): break
print("reached",n,round(time.time()-t0))
