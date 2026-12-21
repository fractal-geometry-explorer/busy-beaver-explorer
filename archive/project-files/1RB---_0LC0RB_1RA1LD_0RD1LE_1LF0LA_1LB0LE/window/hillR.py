import sys,random,os; sys.argv=['x','1','0','0']
exec(open('/tmp/w/fracv.py').read().split('random.seed(int(FV[1]))')[0])
KC=int(os.environ.get('KC','4'))
def exc(ts):
    w=0
    for t in ts: w+= -1 if t=='D' else 1
    return w
def sc(F,I):
    if not okf(F) or Sof(Pt+F)>9: return -1,''
    X=P+''.join(T[c] for c in ''.join(F)+I); tr=[]
    for k in range(1,KC+1):
        try: X=epoch(X); t=toks(X)
        except Halt: return 10**6,'HALT'
        if None in t: return 10**5,'impure'
        s=Sof(t[:-17]) if exc(t)==17 else 1e9
        tr.append('%.1f'%s)
        if inv(t): return k*10000+sum(float(x) for x in tr[:-1])/1000,'ret%d '%k+','.join(tr)
    return (KC+1)*10000,'NORET '+','.join(tr)
random.seed(int(os.environ.get('SEED','1')))
best=None;bs=-2
for _ in range(60):
    k=random.randint(6,30)
    if random.random()<0.5: F=['D']*k+[random.choice('ab') for _ in range(k+8)]
    else:
        F=[];w=-8;L=random.randint(15,90)
        while len(F)<L or w!=0:
            t='D' if (w>=1 or (len(F)>=L and w>0) or random.random()<0.5) else random.choice('ab')
            F.append(t); w+= -1 if t=='D' else 1
            if len(F)>4*L: break
        if w!=0: continue
    I=random.choice(Is); s,d=sc(F,I)
    if s>bs: bs,best,bd=s,(F,I),d
print('start',bs,bd,flush=True); F,I=best
for it in range(int(os.environ.get('IT','600'))):
    F2=F[:]; I2=I
    for _ in range(random.randint(1,3)):
        r=random.random(); j=random.randrange(len(F2))
        if r<0.4 and F2[j]!='D': F2[j]='a' if F2[j]=='b' else 'b'
        elif r<0.7 and j+1<len(F2): F2[j],F2[j+1]=F2[j+1],F2[j]
        elif r<0.85: F2[j:j]=[random.choice('ab'),'D'] if random.random()<.5 else ['D',random.choice('ab')]
        elif r<0.95 and len(F2)>4:
            js=[i for i,t in enumerate(F2) if t=='D']; ks=[i for i,t in enumerate(F2) if t!='D']
            a=random.choice(js); b=random.choice(ks)
            for i in sorted([a,b],reverse=True): del F2[i]
        else: I2=random.choice(Is)
    s,d=sc(F2,I2)
    if s>=bs:
        if s>bs: print(it,'%.3f'%s,d,''.join(F2),I2,flush=True)
        bs,F,I,bd=s,F2,I2,d
print('best',bs,bd,''.join(F),I)
