import sys,random,collections
from ngtest import *
fn,k,T,ntest,seed,maxlen=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6])
random.seed(seed)
G=set()
for ln in open(fn).read().split('\n')[50:]:
    if ':' in ln: G|=grams(word(toks_of_line(ln),T),k)
for rnd in range(200):
    succ=collections.defaultdict(list)
    for g in G: succ[g[:-1]].append(g[-1])
    starts=[g for g in G if g[0]=='^']
    new=set(); halts=[]; other=collections.Counter(); n=0
    for t in range(ntest):
        w=list(random.choice(starts))
        while w[-1]!='$' and len(w)<maxlen:
            nx=succ.get(tuple(w[-(k-1):]))
            if not nx: break
            w.append(random.choice(nx))
        if w[-1]!='$': continue
        n+=1
        toks=[]
        for x in w[1:-1]:
            if x[0]=='b':
                m=int(x[1:])
                if m==T: m=T+random.choice([0,0,1,2,3,5,9])
                toks.append(str(m))
            else: toks.append('.'+x[1:])
        r=bounce(toks)
        if r=='HALT': halts.append(' '.join(toks)); continue
        if isinstance(r,str): other[r]+=1; continue
        new|=grams(word(r,T),k)-G
    print('round',rnd,'G',len(G),'tested',n,'new',len(new),'halts',len(halts),dict(other),flush=True)
    for hh in halts[:3]: print('   HALT',hh)
    if not new and not halts: break
    G|=new
seps=sorted({x for g in G for x in g if x[0]=='s'})
print('seps',seps)
import pickle; pickle.dump(G,open('G_%d_%d.pkl'%(k,T),'wb'))
