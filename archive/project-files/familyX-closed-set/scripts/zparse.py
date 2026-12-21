import sys, re
from collections import Counter
sys.path.insert(0,'.')
import vxrec as vx
T={'D':'1100','o':'0110','i':'0010'}
SUF={}
for c,b in T.items():
    for k in range(1,4): SUF.setdefault(b[k:],c.lower()+str(k))
def zparse(w):
    w=w.rstrip('0'); w=w+'0'*((-len(w))%4+4)
    n=len(w); INF=10**9
    best=[INF]*(n+1); ch=[None]*(n+1)
    # allow trailing zeros as padding
    for j in range(n,-1,-1):
        if set(w[j:])<={'0'}: best[j]=0; ch[j]=('E',n-j)
    for j in range(n-1,-1,-1):
        if ch[j] and ch[j][0]=='E': continue
        for c,b in T.items():
            if w.startswith(b,j) and best[j+4]<best[j]: best[j]=best[j+4]; ch[j]=(c,4)
        if w[j]=='0' and best[j+1]+1<best[j]: best[j]=best[j+1]+1; ch[j]=('Z',1)
        if w[j]=='1' and best[j+1]+100<best[j]: best[j]=best[j+1]+100; ch[j]=('1',1)
    # suffix start
    b0=best[0]; c0=None
    for s,c in SUF.items():
        if w.startswith(s) and best[len(s)]<b0: b0=best[len(s)]; c0=(s,c)
    out=[]; j=0
    if c0: out.append('<'+c0[0]+'>'); j=len(c0[0])
    while j<n:
        c,l=ch[j]
        if c=='E': break
        out.append(c); j+=l
    return b0,out
if __name__=='__main__':
    R=int(sys.argv[1])
    x=vx.VX(vx.M1); x.start()
    seen=set(); st=Counter(); ex={}
    def rec(i,k=0):
        w=''.join(map(str,x.t[i:])).rstrip('0')
        if w in seen: return
        seen.add(w)
        c,out=zparse(w)
        key=(c//100, c%100)
        st[key]+=1
        ex.setdefault(key,[]).append((x.round_no,''.join(out)))
    vx.REC=lambda self,i,k=0: rec(i,k)
    while x.round_no<R: x.round(); rec(0)
    def rl(s): return re.sub(r'(D|o|i)\1{3,}', lambda m: m.group(1)+'^%d'%len(m.group(0)), s)
    for k in sorted(st): 
        print(k,st[k])
        for r,s in ex[k][-3:]: print('   ',r,rl(s)[:160])
