from jinv import *
import sys
random.seed(int(sys.argv[1]))
def stats(w):
    d=decomp(w)
    if d is None or 'bad' in d or d['I'] not in (''.join(I0),''.join(I1)): return None
    v=float(d['f'])-(1 if d['I']==''.join(I0) else 0)
    S=float(sum(F(2)**e for e in []))
    return (d['maxG'], float(d['SG']), len(d['F']), v, d['oklen'])
def rg(rng):
    G=[]; e=-8; LG=rng.randint(0,120); cap=rng.choice([-1,-4,-8])
    while len(G)<LG:
        t=rng.choice('Doi')
        if e+(-1 if t=='D' else 1)>cap: t='D'
        G.append(t); e+= -1 if t=='D' else 1
    while e>-2: G.append('D'); e-=1
    return G,e
rows=[]
for trial in range(int(sys.argv[2])):
    G,e=rg(random); L=-e; v=random.uniform(-0.02,0.04)
    Iw,f=(I0,1+v) if v<0 else (I1,v)
    nn=int(f*2**L); Fd=['i' if (nn>>j)&1 else 'o' for j in range(L)]
    w=Pre+G+Fd+Iw; hist=[stats(w)]
    for ep in range(int(sys.argv[3])):
        try: w,fl=epoch(w)
        except NoFlush: hist.append('NOFLUSH'); break
        hist.append(stats(w)+(fl,) if stats(w) else None)
        if hist[-1] is None: break
    rows.append(hist)
for k in range(1,int(sys.argv[3])+1):
    ok=[r[k] for r in rows if len(r)>k and r[k] not in (None,'NOFLUSH')]
    bad=[r for r in rows if len(r)>k and r[k] in (None,'NOFLUSH')]
    if ok:
        print('after',k,'n',len(ok),'bad',len(bad),'maxG',max(x[0] for x in ok),'SG',max(x[1] for x in ok),'minF',min(x[2] for x in ok),'v',min(x[3] for x in ok),max(x[3] for x in ok),'maxfl',max(x[5] for x in ok))
