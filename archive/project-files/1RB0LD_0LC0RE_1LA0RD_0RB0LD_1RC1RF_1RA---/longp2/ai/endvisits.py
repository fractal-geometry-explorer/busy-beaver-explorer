exec(open('/tmp/w/cview.py').read().split("li=int(sys.argv[1])")[0])
import collections
cnt=collections.Counter()
for li in range(int(sys.argv[1]),int(sys.argv[2])):
    tape,p,s,lo,hi=load(li); lo0=lo; B0=p
    t=0; ov=None; visits=0; away=True
    while t<3000000:
        c=tape.get(p,0); tr=T[(s,c)]
        if tr is None: visits=-99; break
        if tr[0]: tape[p]=1
        else: tape.pop(p,None)
        p+=tr[1]; s=tr[2]; t+=1
        if p<lo0 and ov is None: ov=t
        if ov:
            if p<=lo0+6 and away: visits+=1; away=False
            if p>lo0+40: away=True
            if p==B0: break
    cnt[visits]+=1
print(cnt)
