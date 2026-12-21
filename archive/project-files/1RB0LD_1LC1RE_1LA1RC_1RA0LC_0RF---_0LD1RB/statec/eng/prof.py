import cProfile,pstats
from driver2 import *
import driver2
lens=[];fails=[0]
ob=driver2.bfs
def bfs2(c,**k):
    r=ob(c,**k)
    if r: lens.append(len(r[0]))
    else: fails[0]+=1
    return r
driver2.bfs=bfs2
cProfile.run("res=drive2(CFGS[0],300)","/tmp/w/prof.out")
p=pstats.Stats("/tmp/w/prof.out"); p.sort_stats('cumtime').print_stats(15)
from collections import Counter
print(Counter(lens),fails)
