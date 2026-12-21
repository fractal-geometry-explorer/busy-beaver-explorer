import sys,random
sys.path.insert(0,'/home/user/w2')
from bfit import mk, run2
random.seed(int(sys.argv[1]))
bad=0
for t in range(int(sys.argv[2])):
    d=dict(a=random.randint(8,20),b=random.randint(8,20),x=random.randint(12,60),y=random.randint(14,60),P=random.choice((0,1)),
           q=random.randint(14,60),z=random.randint(16,60),w=random.randint(12,60),c=random.randint(200,300))
    r=run2(*mk(**d),'B',2*10**6)
    pred=(d['y']-1+d['P'],d['q']-4+d['P'],d['z']-12-d['P'],(d['w']-2,d['c']+1))
    got=(r[1],r[2],r[3],r[4][0][0]) if r and r[0]!='HALT' else r
    ok= got==pred
    bad+= not ok
    if not ok: print(d,pred,got)
print('bad',bad)
