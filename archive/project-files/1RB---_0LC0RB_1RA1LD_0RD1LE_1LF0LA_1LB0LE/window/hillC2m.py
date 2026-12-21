exec(open('/tmp/w/invc.py').read().split('random.seed(11)')[0])
import random,os
_invc0=invc
MX=int(os.environ.get('MX','17'))
def invc(ts):
    if not _invc0(ts): return False
    w=0
    for t in ts:
        w+= -1 if t=='D' else 1
        if w>MX: return False
    return True
def sc(h,top):
    B=Pt+h+top
    if not invc(B): return -1,None
    Y=''.join(h+top)
    try:
        t1=toks(epoch(P+''.join(T[c] for c in Y)))
        if None in t1 or exc(t1)!=17: return 10**8,'OUT1'
        s1=Sof(t1[:-17])
        t2=toks(epoch(P+''.join(T[c] for c in ''.join(t1[40:]))))
    except Halt: return 10**9,'HALT'
    if not invc(t2): return 10**8,'OUT2 s1=%.1f'%s1
    return Sof(t2[:-17]),'in s1=%.1f'%s1
random.seed(int(os.environ.get('SEED','1')))
# find a starting point with large S_out from random sampling like HM=4
best=None; bs=-1
for _ in range(300):
    top=[random.choice('ab') for _ in range(17)]; need=17-exc(top)
    h=[]; w=-8; L=random.randint(10,150); pD=random.choice([0.3,0.4,0.45])
    while len(h)<L or w!=need:
        if w>4: t='D'
        elif len(h)>=L: t='D' if w>need else random.choice('ab')
        else: t='D' if random.random()<pD else random.choice('ab')
        h.append(t); w+= -1 if t=='D' else 1
        if len(h)>5*L: break
    if w!=need: continue
    s,_=sc(h,top)
    if s>bs: bs,best=s,(h,top)
print('start',bs,flush=True)
h,top=best
for it in range(int(os.environ.get('IT','800'))):
    h2=h[:]; top2=top[:]
    for _ in range(random.randint(1,3)):
        if random.random()<0.8 and h2:
            k=random.randrange(len(h2)); r=random.random()
            if r<0.5: h2[k]=random.choice('abD')
            elif r<0.75: h2.insert(k,'D'); h2.insert(random.randrange(len(h2)),random.choice('ab'))
            elif len(h2)>4: 
                # remove a D and a digit to keep excess
                ds=[i for i,t in enumerate(h2) if t=='D']; gs=[i for i,t in enumerate(h2) if t!='D']
                if ds and gs:
                    a,b=random.choice(ds),random.choice(gs)
                    for i in sorted([a,b],reverse=True): h2.pop(i)
        else:
            k=random.randrange(17); top2[k]=random.choice('ab')
    s,r=sc(h2,top2)
    if s>=bs:
        if s>bs: print(it,'%.2f'%s,r,''.join(h2),''.join(top2),flush=True)
        bs,h,top=s,h2,top2
print('best',bs)
