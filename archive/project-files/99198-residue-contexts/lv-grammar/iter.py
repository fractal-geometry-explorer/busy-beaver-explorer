import pickle,random,subprocess,collections,sys
n=int(sys.argv[1]); rounds=int(sys.argv[2]); N=int(sys.argv[3])
_,G=pickle.load(open('G%d.pkl'%n,'rb'))
for r in range(rounds):
    succ=collections.defaultdict(list)
    for g in G: succ[g[:-1]].append(g[-1])
    rng=random.Random(100+r); lines=[]
    for _ in range(N):
        ctx=('S',)*(n-1); out=[]; lim=rng.randint(3,60)
        while True:
            ch=succ[ctx]; 
            if not ch: break
            x=rng.choice(ch)
            if x=='E':
                if len(out)>=2 or len(ch)==1: break
                x=rng.choice([c for c in ch if c!='E'])
            out.append(x); ctx=(ctx+(x,))[1:]
            if len(out)>lim and 'E' in succ[ctx]: break
        lines.append(' '.join(out))
    res=subprocess.run(['./chk','3000000','200'],input='\n'.join(lines)+'\n',capture_output=True,text=True).stdout.split('\n')
    h=0; new=set(); v=0
    for line in res:
        t=line.split()
        if not t: continue
        if t[0]=='HALT': h+=1
        elif t[0]=='V':
            v+=1; s=['S']*(n-1)+t[1:]+['E']
            for i in range(len(s)-n+1):
                g=tuple(s[i:i+n])
                if g not in G: new.add(g)
    maxrun=max(int(x) for g in G for x in g if x not in('S','E') and not x.startswith('Z'))
    print('round',r,'grams',len(G),'halts',h,'visits',v,'new',len(new),'max run',maxrun,sorted(new)[:6],flush=True)
    if h or not new: break
    G|=new
pickle.dump((n,G),open('G%d_grown.pkl'%n,'wb'))
