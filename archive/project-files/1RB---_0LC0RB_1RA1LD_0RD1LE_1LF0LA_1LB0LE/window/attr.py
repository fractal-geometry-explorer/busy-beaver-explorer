import sys,random,os; sys.argv=['x','1','0','0']
exec(open('/tmp/w/fracv.py').read().split('random.seed(int(FV[1]))')[0])
def exc(ts):
    w=0
    for t in ts: w+= -1 if t=='D' else 1
    return w
random.seed(int(os.environ.get('SEED','1'))); res={}
for n in range(int(os.environ.get('N','300'))):
    F=[];w=-8;L=random.randint(15,120);pD=random.choice([.45,.5,.55])
    while len(F)<L or w!=0:
        t='D' if (w>=1 or (len(F)>=L and w>0) or random.random()<pD) else random.choice('ab')
        F.append(t); w+= -1 if t=='D' else 1
        if len(F)>4*L: break
    if w!=0: continue
    I=''.join(random.choice('ab') for _ in range(17))
    X=P+''.join(T[c] for c in ''.join(F)+I); hist=[]
    try:
        for k in range(10):
            X=epoch(X); t=toks(X)
            if None in t: hist.append('impure'); break
            hist.append((''.join(t[-17:]),round(Sof(t[:-17]),2)))
    except Halt: hist.append('HALT')
    last=hist[-1]; key=last if isinstance(last,str) else last[0]
    r=res.setdefault(key,[0,set()]); r[0]+=1
    if not isinstance(last,str): r[1].add(last[1])
for k,v in sorted(res.items(),key=lambda x:-x[1][0]): print(v[0],k,sorted(v[1])[:3],sorted(v[1])[-3:])
