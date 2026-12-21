import sys,random,collections,pickle,os
from ngtest import *
k,T,seed,maxlen,rounds=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
random.seed(seed)
cache='G0f_%d_%d_%d.pkl'%(k,T,P)
if os.path.exists(cache): G0=pickle.load(open(cache,'rb'))
else:
    G0=set()
    for fn in ['d3e8.txt','d1e11all.txt']:
        for ln in open(fn):
            if ':' in ln: G0|=grams(word(toks_of_line(ln),T),k)
    pickle.dump(G0,open(cache,'wb'))
print('real grams',len(G0),flush=True)
G=set(G0); prov={}; bad_out={}
REAL={'.0','.00','.01','.000','.001','.011','.0000'}
def sample(succ,starts):
    w=list(random.choice(starts))
    while w[-1]!='$' and len(w)<maxlen:
        nx=succ.get(tuple(w[-(k-1):]))
        if not nx: return None
        w.append(random.choice(nx))
    return w if w[-1]=='$' else None
def concrete(w):
    toks=[]
    for x in w[1:-1]:
        if x[0]=='b':
            y=x[1:].rstrip('fW')
            if 'm' in y:
                a,r=map(int,y.split('m')); m=a+random.choice([0,1,2,3,5,9,17]); m+= (r-m)%P
            else: m=int(y)
            toks.append(str(m))
        else: toks.append('.'+x[1:].rstrip('fW'))
    return toks
def explain(g,depth,ind=''):
    if g in G0: return
    if g not in prov: print(ind,'??',g); return
    r,i,o=prov[g]
    print(ind+'gram',g,'round',r); print(ind+'  from',i); print(ind+'  to  ',o)
    if depth>0:
        for g2 in sorted(grams(word(i.split(),T),k)-G0, key=lambda g:prov.get(g,(99,))[0])[:2]:
            explain(g2,depth-1,ind+'    ')
for rnd in range(rounds):
    succ=collections.defaultdict(list)
    for g in G: succ[g[:-1]].append(g[-1])
    starts=[g for g in G if g[0]=='^']; new={}
    halts=[]
    for t in range(3000):
        w=sample(succ,starts)
        if not w: continue
        toks=concrete(w); r=bounce(toks)
        if r=='HALT': halts.append(toks); continue
        if isinstance(r,str): continue
        if any(x[0]=='.' and x not in REAL for x in r): halts.append(toks); bad_out[' '.join(toks)]=' '.join(r); continue
        for g in grams(word(r,T),k)-G:
            if g not in new or len(toks)<len(new[g][1].split()): new[g]=(rnd,' '.join(toks),' '.join(r))
    print('round',rnd,'G',len(G),'new',len(new),'halts',len(halts),flush=True)
    if halts:
        h=min(halts,key=len); print('HALT input',' '.join(h)); print('   ->',bad_out.get(' '.join(h)))
        for g in sorted(grams(word(h,T),k)-G0, key=lambda g:prov.get(g,(99,))[0])[:3]:
            explain(g,3,'  ')
        break
    prov.update(new); G|=set(new)
    if not new: print('CLOSED'); break
