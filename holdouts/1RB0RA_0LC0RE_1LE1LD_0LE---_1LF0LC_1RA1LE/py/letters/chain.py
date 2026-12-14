"""Check the cleanup engine: v at boundary i+1 = trans(j_i, x_i, k_i, v at boundary i) with k_i = N2(suffix after
letter i), starting from the measured v0, against sigc's measured values.  usage: chain.py WORD (compile sigc.c; path in $SIGC, default ./sigc)"""
import sys,subprocess,functools
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from cap import N2
from parse import parse
from trans import trans, val
@functools.lru_cache(None)
def step(j,x,k,form,v):
    m=1<<(j-1)
    kk = k if k<4*m else (k%(2*m))+2*m      # trans is periodic in k with period 2m (checked for j<=4)
    r=trans(j,x,kk,form,v)
    return r[1] if isinstance(r[0],int) else ('ERR',r)
def check(W,verbose=False):
    out=subprocess.run([os.environ.get('SIGC','./sigc'),'3000000000',W,'1'],capture_output=True,text=True).stdout.splitlines()
    if not out or 'HALT' in out[0] or any('[' in l for l in out): return 'skip'
    L,rest=parse(W); pos=0; suf=[]
    for j,x in L: pos+=2*j+2; suf.append(W[pos:])
    meas=[]
    for l in out[1:]:
        f=l.split()
        if f[0] not in 'LE' or len(f)<3: return 'skip'
        meas.append(val(f[4] if f[0]=='L' else f[2]))
    cur=meas[0]; bad=0
    for i,(j,x) in enumerate(L):
        if cur[0]=='?': break
        nxt=step(j,x,N2(suf[i]),cur[0],cur[1])
        if verbose: print(i,j,x,N2(suf[i])%(2<<(j-1)) ,cur,'->',nxt,'meas',meas[i+1])
        if nxt!=meas[i+1]: bad+=1
        cur=meas[i+1]
    return bad
if __name__=="__main__":
    print(check(sys.argv[1],True))
