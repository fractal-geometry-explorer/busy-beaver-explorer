import itertools, re, random, sys
from fr import run
from collections import Counter
def shape(s):
    # compress: runs of '10' repeated >=3 -> (10)*, runs of 1 >=4 -> 1*
    s=re.sub(r'(?:10){3,}','(10)*',s)
    s=re.sub(r'1{4,}','1*',s)
    return s
C=Counter(); ex={}
rnd=random.Random(5)
for it in range(int(sys.argv[1])):
    L=rnd.randint(0,25)
    pre=[rnd.choice((1,2)) for _ in range(L)]
    stop=rnd.choice([[],[0,1],[0,2],[0,5],[3],[4],[5],[6],[7],[3,1],[4,2]])
    tl=pre+stop+[3,1]
    ev,sep=run(tl)
    for e in ev:
        if type(e[0])!=int: continue
        n,pos,q,_,s=e
        # only token boundaries: cell left of pos+1? record all
        sh=q+':'+shape(s)
        C[sh]+=1; ex.setdefault(sh,tl)
print(len(C))
for k,v in C.most_common(80): print(v,k)
