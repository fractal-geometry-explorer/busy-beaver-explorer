import cProfile,pstats,json
import driver2
from driver2 import *
st=json.load(open('/tmp/w/prof/ckpt.json'))
c=([(tuple(w),n) for w,n in st['cfg'][0]],[(tuple(w),n) for w,n in st['cfg'][1]],st['cfg'][2],st['cfg'][3])
lens=[];fails=[0]
ob=driver2.bfs
def bfs2(c,**k):
    r=ob(c,**k)
    if r: lens.append(len(r[0]))
    else: fails[0]+=1
    return r
driver2.bfs=bfs2
cProfile.run("res=drive2(c,150)","/tmp/w/prof2.out")
p=pstats.Stats("/tmp/w/prof2.out"); p.sort_stats('tottime').print_stats(12)
from collections import Counter
print(Counter(lens),fails)
