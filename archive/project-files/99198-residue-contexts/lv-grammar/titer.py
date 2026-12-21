import random,subprocess,collections,sys
from tok2 import toks
n=int(sys.argv[1]); rounds=int(sys.argv[2]); N=int(sys.argv[3]); grow=int(sys.argv[4])
G=set()
for fn in ('real.lv','lists.lv'):
    for line in open(fn):
        t=line.split()
        if t[0]!='V': continue
        s=[('S',)]*(n-1)+toks([int(x) for x in t[1:]])
        for i in range(len(s)-n+1): G.add(tuple(s[i:i+n]))
for r in range(rounds):
    succ=collections.defaultdict(list)
    for g in G: succ[g[:-1]].append(g[-1])
    rng=random.Random(1000*n+r); lines=[]
    for _ in range(N):
        ctx=(('S',),)*(n-1); runs=[]; lim=rng.randint(2,25); cnt=0
        while True:
            ch=succ[ctx]
            if not ch: break
            nonE=[c for c in ch if c[1]!='E']; E=[c for c in ch if c[1]=='E']
            x=rng.choice(E) if (cnt>=lim and E) or not nonE else rng.choice(nonE)
            k,a=x; kk=k if k<2 else rng.randint(2,12)
            runs+= [2]*kk
            if a=='E': break
            runs.append(a); cnt+=1; ctx=(ctx+(x,))[1:]
        if not runs: runs=[1]
        lines.append(' '.join(map(str,runs)))
    res=subprocess.run(['./chk','3000000','150'],input='\n'.join(lines)+'\n',capture_output=True,text=True).stdout.split('\n')
    h=0; new=set(); v=0; ex=None
    for line in res:
        t=line.split()
        if not t: continue
        if t[0]=='HALT': h+=1
        elif t[0]=='V':
            v+=1; s=[('S',)]*(n-1)+toks([int(x) for x in t[1:]])
            for i in range(len(s)-n+1):
                g=tuple(s[i:i+n])
                if g not in G: new.add(g)
    print('n',n,'round',r,'grams',len(G),'halts',h,'visits',v,'new',len(new),sorted(new,key=str)[:4],flush=True)
    if h or not new or not grow: break
    G|=new
