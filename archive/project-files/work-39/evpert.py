import sys, random
sys.path.insert(0,'.')
from sweeps import Sim, show, norm
random.seed(int(sys.argv[1]))
from collections import Counter
def parse(w):
    out=[]
    for tok in w.split():
        g,c=(tok.split('^')+['1'])[:2]; out.append([(int(g),),int(c)])
    return out
def run(word, nev=4, maxmoves=300000):
    s=Sim(); s.side={'L':[[(0,),1]],'R':parse(word)}; s.d='R'; s.q='E'; s.w=(1,0)
    e=0
    for _ in range(maxmoves):
        r=s.move()
        if r=='halt': return 'halt',e
        if r=='turn' and s.d=='L' and s.side['R']!=[[(0,),1]]: return 'bounce',e
        if r=='turn' and s.d=='R' and s.side['L']==[[(0,),1]]:
            e+=1
            if e>=nev: return 'ok',e
    return 'max',e
res=Counter(); ex={}
shapes=[lambda r:f"1^{r(2,60)} 2", lambda r:f"1 2^{r(1,40)} 1^{r(1,60)} 2",
        lambda r:f"1^{r(1,40)} 2^{r(1,40)} 3 1^{r(1,60)} 2 1 2",
        lambda r:f"1 2^{r(1,30)} 3 1^{r(1,50)} 2^{r(1,30)} 1^{r(1,60)} 2"]
for i in range(int(sys.argv[2])):
    k=i%len(shapes); w=shapes[k](random.randint)
    o,e=run(w); res[(k,o)]+=1
    if o in ('bounce','halt') and (k,o) not in ex: ex[(k,o)]=(w,e)
print(sorted(res.items())); 
for k,v in ex.items(): print(k,v)
