import re, collections
from macro2 import run
from macro import fmt
cnt=collections.Counter()
def lg(r,s,g):
    # build cells with token index map
    cells=[];own=[]
    for i,x in enumerate(g):
        if x[0]=='t': w="110"*x[1]
        elif x[0]=='U': w=("110"*x[1]+"01101101010")*x[2]
        elif x[0]=='D': w="01101101010"
        else: w=x[1]
        cells.append(w); own+= [i]*len(w)
    s="".join(cells)
    for m in re.finditer("(?=111)",s):
        i=own[m.start()+1]
        ctx=re.sub(r'\d+','#',fmt(g[max(0,i-1):i+3]))
        cnt[ctx]+=1
run(2e10, log=lg)
for k,v in cnt.most_common(): print(v,k)
