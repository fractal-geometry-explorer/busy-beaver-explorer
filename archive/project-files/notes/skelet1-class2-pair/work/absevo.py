import sys,time,pickle,collections; sys.path.insert(0,'py')
from counter import *
from tparse import parse_tokens
from absrle import toks, fmtI
from absm import step
M=sys.argv[1]; N=int(sys.argv[2]); secs=float(sys.argv[3]); ntop=int(sys.argv[4])
st,s0,k0=first_K(M); cnt=[0]; got=[None]
def log(steps,sweeps,state,why,pre):
    cnt[0]+=1
    if cnt[0]>=N: got[0]=parse_tokens(build(*state)); return False
    return True
drive(st,s0,k0,log)
it,a,b=got[0]; print('start',len(it),'items; top:',fmtI(it[:12],a,b))
pickle.dump((it,a,b),open('abs_%s_%d.pkl'%(M,N),'wb'))
t0=time.time(); n=0; prev=None; rules=collections.Counter()
while time.time()-t0<secs:
    try: it,a,b,r=step(it,a,b)
    except Exception as e: print('NI at',n,e,fmtI(it[:15],a,b)); break
    n+=1; rules[r]+=1
    top=fmtI(it[:ntop],0,0)
    if top!=prev: print(n,len(it),top); prev=top; sys.stdout.flush()
print('sweeps',n,rules,'len',len(it))
pickle.dump((it,a,b),open('abs_%s_end.pkl'%M,'wb'))
