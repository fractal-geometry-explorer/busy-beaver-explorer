import sys,time
sys.argv=['x','1']
exec(open('/tmp/gc/runchk.py').read().split("ok=0")[0])
from collections import Counter
W=WS[1][6:]; tot=Counter(); t0=time.time()
NR=int(sys.argv[1]) if False else int(__import__('os').environ.get('NR','100'))
for k in range(1,NR+1):
    try: st,steps,c,rest,gi=round_(W)
    except Fail as e: print('round',k,'FAIL',e); break
    ks=st['ks']; kl=ks[-1]; ks0=ks[:-1]; n=st['n']; x=st['T']+2*c-(7*n+8)
    if not(n>=1 and kl>=52): print('round',k,'end cond fails',n,kl); break
    pred=[[0,kl-52],[1,6]]+S3B(KS(n,x)+ks0)+TAIL
    if gi<len(W): pred+=[[0,rest]]+W[gi+1:]
    tot.update(s[0] for s in steps)
    if k<len(WS)-1: assert pred==WS[k+1][6:],k
    W=pred
    if k%20==0: print(k,'ok',dict(tot),'len W',len(W),'max bits',max(r[1] for r in W).bit_length(),round(time.time()-t0),flush=True)
print('done',k,dict(tot))
