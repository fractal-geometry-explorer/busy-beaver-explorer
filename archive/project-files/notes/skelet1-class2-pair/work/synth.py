import sys,time,collections
from absrle import fmtI
from absm import step, normalize
items=eval(sys.argv[1]); a,b=int(sys.argv[2]),int(sys.argv[3]); N=int(sys.argv[4]); ntop=int(sys.argv[5])
it,a,b=normalize(items,a,b); prev=None; rules=collections.Counter()
for n in range(N):
    try: it,a,b,r=step(it,a,b)
    except Exception as e: print('NI at',n,repr(e),fmtI(it[:20],a,b)); break
    rules[r]+=1
    top=fmtI(it[:ntop],0,0)[:-10]
    if top!=prev: print(n,r,len(it),top,'| a=%d b=%d'%(a.bit_length(),b.bit_length())); prev=top
print(n,rules)
