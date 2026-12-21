# collect token k-grams of visit arguments in the run (rounds 5..R)
import sys, pickle
sys.path.insert(0,'/home/user/bbe/holdouts/1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/py')
import vx
TOKS=[('1100','D'),('0110','o'),('0010','i'),('0001','a'),('0011','c')]
def parse(w):
    w=w.rstrip('0'); n=len(w)
    INF=10**9; best=[INF]*(n+1); ch=[None]*(n+1); best[n]=0
    for j in range(n-1,-1,-1):
        for t,c in TOKS:
            if w.startswith(t,j) and j+4<=n and best[j+4]+0<best[j]: best[j]=best[j+4]; ch[j]=(c,4)
        if best[j+1]+1<best[j]: best[j]=best[j+1]+1; ch[j]=(w[j],1)
    out=[]; j=0
    while j<n:
        c,l=ch[j]
        if l==1:
            if out and out[-1].startswith('#'): out[-1]+=c
            else: out.append('#'+c)
        else: out.append(c)
        j+=l
    return out
if __name__=='__main__':
    R=int(sys.argv[1]); K=int(sys.argv[2])
    x=vx.VX(vx.M1); x.start()
    grams=set(); words=set()
    def rec(i):
        w=''.join(map(str,x.t[i:]))
        key=w.rstrip('0')
        if key in words: return
        words.add(key)
        seq=parse(key)+['E']*(K-1)
        for a in range(len(seq)-K+1): grams.add(tuple(seq[a:a+K]))
    class P(dict):
        def __setitem__(self,i,v): rec(i)
        def get(self,i,d=0): return 0
    x.prof=P()
    orig=vx.VX.V
    def V(self,i,n):
        rec(i); r=orig(self,i,n); rec(i); return r
    vx.VX.V=V
    rec(0)
    while x.round_no<R:
        x.round(); rec(0)
    pickle.dump((K,grams,words),open('grams_%d_%d.pkl'%(R,K),'wb'))
    print('words',len(words),'grams',len(grams))
