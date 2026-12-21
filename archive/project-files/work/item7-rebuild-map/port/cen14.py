import sys, random, collections; sys.path.insert(0,'/home/user/work/port'); sys.path.insert(0,'/home/user/bbe/holdouts/1RB1LE_1RC0RB_1RD1LF_1LA0LC_1LD0LA_---0RE/py')
import vis14, closed
def enc(t): return ''.join('100' if c=='1' else '000' for c in t)
def isw(s): return len(s)%3==0 and all(s[k:k+3] in ('000','100') for k in range(0,len(s),3))
def dec(s): return ''.join('1' if s[k:k+3]=='100' else '0' for k in range(0,len(s),3))
def classify(L, E, top):
    p=0
    while p<len(L) and p<len(E) and L[p]==E[p]: p+=1
    # back off to a usable boundary
    for q in range(p, -1, -1):
        rest=L[q:]
        if q%3==2 and q>=2 and L[q-2:q]=='10' and isw(rest):
            T=top[:(q+1)//3]
            return ('J', len(top)-len(T), dec(rest))           # consumed digits, A (top first)
        if q%3==0:
            for r in range(0,7):
                body=rest[:len(rest)-r] if r else rest
                if isw(body): return ('R', len(top)-q//3, rest[len(rest)-r:] if r else '', dec(body))
    return ('?',)
def run(T, B, seed, b=None):
    random.seed(seed); cnt=collections.Counter(); ex={}
    for t in range(T):
        bb=random.randint(0,1) if b is None else b
        N=(1<<B)|random.getrandbits(B); n=N.bit_length()-1; top=bin(N)[2:]; E=enc(top)
        prev=('start','f%d'%bb,0,'')
        low=top[::-1]
        for x in vis14.trace(N,n,1,bb,lim=10**6):
            if x[0]=='phase': continue
            if x[0] in ('END','HALT'): cnt[(prev, x[0])]+=1; break
            c=classify(x[1],E,top)
            if c[0]=='?': cnt[(prev,'?')]+=1; ex.setdefault((prev,'?'),N); break
            # describe the digits read between prev and this visit
            read=low[prev[2]:c[1]]  # original digits newly consumed (low first)
            if c[0]=='R':
                key=(prev[0],prev[1],prev[3], read, '->', 'R', x[0], c[2], c[3][::-1][:len(c[3])])
                cnt[key]+=1; ex.setdefault(key,N)
                prev=('R',x[0],c[1],c[2])
            else:
                key=(prev[0],prev[1],prev[3], read, '->', 'J', x[0], c[2][::-1])
                cnt[key]+=1; ex.setdefault(key,N); break
    return cnt, ex
if __name__=='__main__':
    cnt,ex=run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
    agg=collections.Counter()
    for k,v in cnt.items():
        if len(k)==2: agg[(k[0][0],k[0][1],k[0][3],k[1])]+=v; continue
        agg[k[:3]+(k[3] if len(k[3])<=5 else k[3][:3]+'..'+k[3][-2:],)+k[4:8]+((k[8][:4]+('..' if len(k[8])>4 else '')) if len(k)>8 else '',)]+=v
    for k,v in sorted(agg.items(), key=lambda kv:-kv[1])[:int(sys.argv[4])]: print(v,k)
