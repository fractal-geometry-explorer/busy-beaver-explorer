import sys,time,collections,pickle
from absrle import fmtI
from absm import normalize
from fastabs import fstep
src=sys.argv[1]
if src.endswith('.pkl'): it,a,b=pickle.load(open(src,'rb'))
else: it=eval(src); a,b=3,3
secs=float(sys.argv[2]); ntop=int(sys.argv[3])
it,a,b=normalize(it,a,b); prev=None; rules=collections.Counter(); t0=time.time(); sw=0; n=0
while time.time()-t0<secs:
    try: it,a,b,r,k=fstep(it,a,b)
    except Exception as e: print('NI at',n,repr(e),fmtI(it[:25],a,b)); break
    rules[r]+=1; sw+=k; n+=1
    top=fmtI(it[:ntop],0,0)[:-10]
    if top!=prev: print(n,'sw 2^%d'%sw.bit_length(),r,len(it),top,'| a~2^%d'%a.bit_length()); prev=top; sys.stdout.flush()
print(n,rules)
pickle.dump((it,a,b),open('fsynth_end.pkl','wb'))
