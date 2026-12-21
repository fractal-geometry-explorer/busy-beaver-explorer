import sys
import eng
from sweepcat import comp
bl=list(map(int,sys.argv[1:-1])); K=int(sys.argv[-1])
s=[0,1]+[0,1]*bl[0]
for x in bl[1:]: s+=[1,1,0]+[0,1]*x
end=len(s)
tape=dict((i,1) for i,b in enumerate(s) if b); h=0;q='E';n=0;mx=0;cnt=0;started=False
while cnt<K:
    t=eng.TR[(q,tape.get(h,0))]
    if t is None: print('HALT'); break
    lo=min(tape); hi=max(tape)
    if h>=end-6: started=True
    if started and n%1==0:
        print(n, comp(''.join(str(tape.get(i,0)) for i in range(lo,h)))+' '+q+'> '+comp(''.join(str(tape.get(i,0)) for i in range(h,hi+1)))); cnt+=1
    w,d,q=t
    if w: tape[h]=1
    else: tape.pop(h,None)
    h+=d; n+=1
