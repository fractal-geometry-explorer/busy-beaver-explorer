# Fate of a U wall: region [BIG]S0 [B]S1 [0]S1 [r]S3 (+ optional next digit [s]Sq) [BIG] ; carries arrive from the end.
import sys, itertools
sys.path.insert(0,'.')
from trace import SP, D
STD={'S','S0','S1','S2','S3'}
BIG=10**6
def fate(st, maxsw=400):
    seen_exotic=False; path=[]; n0=len(st[1])
    for i in range(maxsw):
        ex=[w for w,_ in st[1] if w not in STD]
        if ex: seen_exotic=True; path.append('/'.join(ex))
        elif len(st[1])!=n0: seen_exotic=True
        elif seen_exotic: return 'STD',i,path
        r=SP.sweep(st)
        if r[0]!='ok': return r[0].upper(),i,path
        st=r[1]
    return 'LIMIT',maxsw,path
def compress(p):
    out=[]
    for x in p:
        if not out or out[-1][0]!=x: out.append([x,1])
        else: out[-1][1]+=1
    return ' '.join(f'{a}x{b}' if b>1 else a for a,b in out)
if __name__=='__main__':
    for B in (0,1,5):
      for r in range(0,14):
        for nxt in [None]+[(q,s) for q in ('S0','S1','S2','S3') for s in (0,1,2,3,5,9)]:
            dig=[('S0',BIG),('S1',B),('S1',0),('S3',r)]
            if nxt: dig.append((nxt[0],nxt[1]))
            res,i,p=fate((False,dig,BIG,'E'))
            if res!='STD' or nxt is None:
                print(B, r, nxt, res, i, compress(p)[:150], flush=True)
