import random,sys,collections
from ngtest import bounce
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); minb=int(sys.argv[3])
seps=sys.argv[4].split(',')
C=collections.Counter(); ex=[]
for t in range(N):
    nb=random.randint(1,8)
    toks=['.0']
    for i in range(nb):
        toks.append(str(random.choice([minb,minb,minb+1,minb+2,minb+3,6,9])))
        if i<nb-1: toks.append('.'+random.choice(seps))
    # run several bounces
    cur=toks
    for b in range(int(sys.argv[5])):
        r=bounce(cur)
        if r=='HALT': C['halt']+=1; ex.append((' '.join(toks),b)); break
        if isinstance(r,str): C[r]+=1; break
        cur=r
    else: C['ok']+=1
print(C)
ex.sort(key=lambda e:len(e[0]))
for e in ex[:12]: print(e)
