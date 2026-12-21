import random
from fastabs import fstep
from absm import step, normalize
random.seed(5); bad=0
for t in range(300):
    it=[(1,1,0),'M',(1,13,1),('Y',35),(0,0,15),(1,1,random.randint(1,9))]+[(random.randint(0,1),random.randint(2,6),random.randint(1,8)) for _ in range(random.randint(1,4))]
    a,b=3,3; it,a,b=normalize(it,a,b)
    x=(list(it),a,b); y=(list(it),a,b)
    for s in range(30):
        try: r=fstep(*x)
        except Exception as e: break
        x=r[:3]; n=r[4]
        try:
            for i in range(n): y=step(*y)[:3]
        except Exception as e: print('slow NI',e); bad+=1; break
        if x!=y: print('DIFF',t,s); bad+=1; break
print('bad',bad)
