exec(open('/tmp/w/valmap.py').read().split('import random\nrandom.seed(5)')[0])
import random,os
CV=float(os.environ.get('CV','20')); DV=float(os.environ.get('DV','1'))
def invv(ts):
    if None in ts or ''.join(ts[:40])!=''.join(Pt) or exc(ts)!=17: return False
    return Sof(ts[:-17])<=CV and abs(float(val(ts))-122873)<=DV
def sc(h,top):
    B=Pt+h+top
    if not invv(B): return -1,None
    try: t1=toks(epoch(P+''.join(T[c] for c in ''.join(h+top))))
    except Halt: return 1e9,'HALT'
    if None in t1: return 1e8,'IMPURE'
    if not invv(t1): return 1e7,'OUT'
    return max(Sof(t1[:-17])/CV, abs(float(val(t1))-122873)/DV),'in'
random.seed(int(os.environ.get('SEED','1')))
best=None; bs=-1; tries=0
while tries<400:
    tries+=1
    top=list(random.choice(['baabbbbbbbbbbabbb','aaabbbbbbbbbbabbb'])); need=17-exc(top)
    h=[]; w=-8; L=random.randint(10,100); pD=random.choice([0.35,0.45,0.5])
    while len(h)<L or w!=need:
        if w>3: t='D'
        elif len(h)>=L: t='D' if w>need else random.choice('ab')
        else: t='D' if random.random()<pD else random.choice('ab')
        h.append(t); w+= -1 if t=='D' else 1
        if len(h)>5*L: break
    if w!=need: continue
    s,_=sc(h,top)
    if s>bs: bs,best=s,(h,top)
print('start %.3f'%bs,flush=True)
h,top=best
for it in range(int(os.environ.get('IT','1500'))):
    h2=h[:]; top2=top[:]
    for _ in range(random.randint(1,3)):
        if random.random()<0.7 and h2:
            k=random.randrange(len(h2)); r=random.random()
            if r<0.5: h2[k]=random.choice('abD')
            elif r<0.75: h2.insert(k,'D'); h2.insert(random.randrange(len(h2)),random.choice('ab'))
            else:
                ds=[i for i,t in enumerate(h2) if t=='D']; gs=[i for i,t in enumerate(h2) if t!='D']
                if ds and gs:
                    for i in sorted([random.choice(ds),random.choice(gs)],reverse=True): h2.pop(i)
        else:
            k=random.randrange(17); top2[k]=random.choice('ab')
    s,r=sc(h2,top2)
    if s>=bs:
        if s>bs: print(it,'%.3f'%s,r,''.join(h2),''.join(top2),flush=True)
        bs,h,top=s,h2,top2
print('best %.3f'%bs)
