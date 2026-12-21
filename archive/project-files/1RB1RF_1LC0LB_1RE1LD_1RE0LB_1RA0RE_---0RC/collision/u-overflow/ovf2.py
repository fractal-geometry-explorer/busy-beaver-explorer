import random, itertools
from collections import Counter
exec(open('ent.py').read().split('for st in')[0])
BW=['0011','0001','0111']
def wsx(t,n=12): w=''.join(map(str,t[:4*n])); return ' '.join(w[i:i+4] for i in range(0,len(w),4))
random.seed(5); res=Counter(); ex=[]
for run in range(120):
    k=random.randint(1,4); ds=[random.randrange(3) for _ in range(k)]
    nU=random.randint(1,4); v=random.randrange(3**(nU-1))*3
    U=''.join(UB[(v//3**i)%3] for i in range(nU))
    t=[int(c) for c in '1011'+''.join(BW[d] for d in ds)+'1011'+U]
    bad=None
    for ep in range(8):
        for trip in range(random.randint(60,400)):
            st,t=send('F',t)
            if st!='C': bad=('trip',st); break
        if bad: break
        tape=[1,0,1,1,1,0,0,0]+t
        for j in range(2):
            st,tape=send('F',tape)
            if st!='C': bad=('arr',st); break
        if bad: break
        if tape[:4]!=[1,0,0,1]: bad=('arrshape',); break
        t=tape[4:]
        while t[:4]==[1,0,0,1]: t=t[4:]
    res[bad or 'ok']+=1
    if bad and bad[1]=='HALT': ex.append((run,k,ds,U,bad,wsx(t,30)))
print(res); [print(e) for e in ex]
