import sys,time,collections; sys.path.insert(0,'py')
from counter import *
from tparse import parse_tokens
from absrle import toks, fmtI
from absm import step
st,s0,k0=first_K(sys.argv[1]); K0=int(sys.argv[2]); secs=float(sys.argv[3])
cnt=[0]; c=collections.Counter(); bad=collections.Counter(); ex={}
t0=time.time()
def log(steps,sweeps,state,why,pre):
    cnt[0]+=1
    if cnt[0]<K0: return True
    A=build(*pre); B=build(*state)
    p=parse_tokens(A)
    if p is None: bad['noparse']+=1; return time.time()-t0<secs
    try:
        out=step(*p)
        if toks(*out[:3])==B: c[out[3]]+=1
        else:
            bad['mismatch '+out[3]]+=1; pb=parse_tokens(B); ex.setdefault('mm '+out[3],(cnt[0],fmtI(*p),fmtI(*out[:3]),fmtI(*pb) if pb else 'NOPARSE'))
    except (NotImplementedError,AssertionError) as e:
        k=str(e)[:40]; bad['NI '+k]+=1
        pb=parse_tokens(B); ex.setdefault(k,(cnt[0],fmtI(*p),fmtI(*pb) if pb else 'NOPARSE '+' '.join(w if n==1 else '%s^%s'%(w,n if n<10**6 else 'N') for w,n in B)))
    return time.time()-t0<secs
drive(st,s0,k0,log)
print("specials",cnt[0]); print(c); print(dict(list(bad.items())[:15]))
for k,v in list(ex.items())[:8]: print(k); [print('   ',x[:600] if isinstance(x,str) else x) for x in v]
