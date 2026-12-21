import sys, random
from evf import F
rnd=random.Random(1)
qs=sys.argv[1]; t=int(sys.argv[2]); ls=eval(sys.argv[3])
q='ABCDEF'.index(qs)
for l in ls:
    seen={}
    for it in range(400):
        Y=[rnd.choice((0,1,2,3,4,5,6,7,8)) for _ in range(rnd.randint(0,6))]
        while Y and Y[-1]==0: Y.pop()
        r=F(q,t,l,Y)
        if r[0] in ('HALT','RIGHT','FUEL'): out=r[0]
        else:
            q2,l2,Y2=r[0]
            # longest common suffix
            k=0
            while k<len(Y) and k<len(Y2) and Y[len(Y)-1-k]==Y2[len(Y2)-1-k]: k+=1
            out=(q2,l2,tuple(Y2[:len(Y2)-k]),'|',len(Y)-k)
        key=tuple(Y[:3])
        seen.setdefault(str(out[:3]) if out not in('HALT','RIGHT','FUEL') else out,[]).append(Y)
    print('l=',l)
    for k,v in sorted(seen.items(),key=lambda kv:-len(kv[1]))[:12]: print('   ',len(v),k,v[:3])
