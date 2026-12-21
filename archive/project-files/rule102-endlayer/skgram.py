"""Learned n-gram closure over skeleton words (skelbfs3 abstraction).  usage: skgram.py N K ROUNDS SAMPLES MI"""
import sys, random, collections, pickle, os
sys.argv = [sys.argv[0], '0', '0', sys.argv[5], sys.argv[2]] + sys.argv[1:]
N=int(sys.argv[5]); K=int(sys.argv[6]); ROUNDS=int(sys.argv[7]); SAMP=int(sys.argv[8]); MI=int(sys.argv[9])
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'skelbfs3.py')).read().split('start=sk(')[0]
exec(src)
rng = random.Random(int(os.environ.get('SEED','1')))
def grams(w):
    tt=('^',)*(N-1)+tuple(w)
    return {tt[i:i+N] for i in range(len(tt)-N+1)}
seen=pickle.load(open(f'skel3_m{MI}_K{K}.pkl','rb'))
Gs=set()
for w in seen: Gs|=grams(w)
PK=f'skgram_N{N}_K{K}_m{MI}.pkl'
if os.path.exists(PK): Gs|=pickle.load(open(PK,'rb'))
print('initial',len(Gs),flush=True)
def walk(maxlen=30):
    succ=collections.defaultdict(list)
    for g in Gs: succ[g[:-1]].append(g[-1])
    return succ
for r in range(ROUNDS):
    succ=walk(); new=set(); halts=[]; bad=collections.Counter()
    for _ in range(SAMP):
        ctx=('^',)*(N-1); w=[]
        for _ in range(30):
            nx=succ.get(ctx)
            if not nx: break
            a=rng.choice(nx); w.append(a); ctx=ctx[1:]+(a,)
            if not isinstance(a,str) and a[1]==END: break
        else: continue
        if not w or isinstance(w[-1],str) or w[-1][1]!=END: continue
        for _ in range(3):
            t=conc(w); U=M.G(t)
            if isinstance(U,str):
                if U=='HALT': halts.append((tuple(w),fmt(t)))
                else: bad[U]+=1
                continue
            for y in (0,1): new|=grams(sk(split(U,y)))-Gs
    print('round',r,'new',len(new),'halts',len(halts),dict(bad),flush=True)
    for h in halts[:3]: print('   HALT',h)
    Gs|=new
    pickle.dump(Gs,open(PK+'.tmp','wb')); os.replace(PK+'.tmp',PK)
    if not new and not halts: print('CLOSED (empirically)'); break
print('final',len(Gs))
