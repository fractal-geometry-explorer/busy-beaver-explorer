import sys,time; sys.path.insert(0,'py')
from counter import *
from tparse import parse_tokens
from absrle import toks, fmtI
items=eval(sys.argv[1]); a,b=int(sys.argv[2]),int(sys.argv[3]); secs=float(sys.argv[4]); ntop=int(sys.argv[5])
L=toks(items,a,b)
st=parseK(L)
prev=[None]; cnt=[0]; t0=time.time()
def log(steps,sweeps,state,why,pre):
    cnt[0]+=1
    p=parse_tokens(build(*state))
    if p is None: print(cnt[0],'NOPARSE'); return time.time()-t0<secs
    top=fmtI(p[0][:ntop],0,0)[:-10]
    if top!=prev[0]:
        print(cnt[0],'2^%d steps'%steps.bit_length(),len(p[0]),'items:',top); prev[0]=top
    return time.time()-t0<secs
r=drive(st,0,0,log)
print(r[0],cnt[0])
