import random,sys
exec(open('/tmp/w/units.py').read().split("lines=[")[0])
K=int(sys.argv[1]); ROUNDS=int(sys.argv[2]); SAMPLES=int(sys.argv[3])
random.seed(1)
inc=lambda r: min(r+1,2)
def apass(items,end,rng):
    """items: list of [unit,run]; returns (items,end) or raises"""
    it=[list(x) for x in items]
    newend='3.0' if end=='1.0' else '1.0'
    if end=='3.0' and it: it[-1][1]=inc(it[-1][1])
    i=len(it)-1; carry=True
    while carry and i>=0:
        X,r=it[i]
        if X=='w': i-=1; continue
        if X=='h1': it[i][0]='h0'; i-=1; continue
        if X=='h0': it[i][0]='h1'; carry=False; continue
        if X=='c' and r==-1 and i+1<len(it) and it[i+1][0]=='w':
            it[i]=['w',0]; it[i+1]=['b',it[i+1][1]]; i-=1; continue
        if X=='b':
            if r==-1: raise ValueError('b,-1')
            nr = r-1 if r<2 else rng.choice([1,2])
            if nr==-1:
                nxt = it[i+1][0] if i+1<len(it) else 'END'
                if nxt not in ('a','w'): raise ValueError('c,-1,'+nxt)
            it[i]=['c',nr]; carry=False; i-=1; continue
        if X=='a':
            if i>0: it[i-1][1]=inc(it[i-1][1])
            it[i][0]='b'; i-=1; continue
        if X=='c':
            if r==-1 and (i+1>=len(it) or it[i+1][0]!='a'): raise ValueError('d,-1')
            it[i][0]='d'; carry=False; continue
        if X=='d':
            if r==-1: raise ValueError('a,-1')
            it[i][0]='a'; i-=1; continue
        raise ValueError('unit '+X)
    return it,newend
# seed windows from real data
seqs=[]
for l in open('/tmp/w/m1_tok.txt'):
    s=int(l.split()[0])
    if s<1e6: continue
    u=to_units(addw0(l.split()[1:]))
    items=[(u[i],min(u[i+1],2)) for i in range(0,len(u)-1,2)][3:]
    seqs.append((items,u[-1]))
def wins(items,end):
    seq=['^']+[tuple(x) for x in items]+[end]
    return {tuple(seq[i:i+K]) for i in range(len(seq)-K+1)}
S=set()
for it,e in seqs: S|=wins(it,e)
print('seed windows',len(S))
from collections import defaultdict
for rnd in range(ROUNDS):
    succ=defaultdict(list)
    for w in S: succ[w[:-1]].append(w[-1])
    starts=[w for w in S if w[0]=='^']
    new=set(); errs={}
    for _ in range(SAMPLES):
        w=random.choice(starts); seq=list(w)
        while seq[-1] not in ('1.0','3.0') and len(seq)<60:
            nx=succ.get(tuple(seq[-(K-1):]))
            if not nx: break
            seq.append(random.choice(nx))
        if seq[-1] not in ('1.0','3.0'): continue
        items=seq[1:-1]; end=seq[-1]
        try:
            it2,e2=apass(items,end,random)
        except ValueError as ex:
            errs[str(ex)]=errs.get(str(ex),0)+1
            if errs[str(ex)]<=2: print('ERR',ex,seq[-12:])
            continue
        for x in wins(it2,e2)-S: new.add(x)
    print('round',rnd,'new',len(new),'errs',errs); sys.stdout.flush()
    if not new and not errs: print('CLOSED (sampled)'); break
    S|=new
print('final',len(S))
