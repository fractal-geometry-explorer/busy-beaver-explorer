"""Per side: letters and adjacent letter pairs seen in the lazy tail, concrete-part sizes, growth per overflow."""
import sys, json, time, math
from collections import Counter
from lazy5 import Batched
def spec(x):
    if x=='-': return None
    F,B,l=x.split(','); return (F,B,int(l))
cfg=[l.split() for l in open(sys.argv[1]) if l.strip()]
secs=float(sys.argv[2]); out=open(sys.argv[3],'w')
for tm,ls,rs in cfg:
    z=Batched(tm,spec(ls),spec(rs)); t0=time.time()
    st={s:dict(let=Counter(),pair=Counter(),conc=[],tail=[]) for s in 'LR'}; samples=[]
    while time.time()-t0<secs:
        if z.run_batched(2000): break
        for nm,S in (('L',z.Ls),('R',z.Rs)):
            t=[''.join(map(str,c)) for c,_ in S.tail]
            d=st[nm]; d['conc'].append(len(S.C)); d['tail'].append(len(t))
            for i,c in enumerate(t[:-1]):   # last item may be an opaque rest
                if tuple(map(int,c)) in S.rules: d['let'][c]+=1
                if i+1<len(t)-1: d['pair'][c+'.'+t[i+1]]+=1
        o=z.Ls.overflows+z.Rs.overflows
        samples.append((o, math.log10(max(z.steps,1))))
    raw=z.rawsteps(); lg=math.log10(raw)
    rec=dict(tm=tm,log10_raw=round(lg,2),ovf=[z.Ls.overflows,z.Rs.overflows])
    for nm in 'LR':
        d=st[nm]; n=len(d['conc'])
        h=lambda a: [max(a[:n//4] or [0]),max(a[n//4:n//2] or [0]),max(a[n//2:3*n//4] or [0]),max(a[3*n//4:] or [0])]
        rec[nm]=dict(letters=dict(d['let'].most_common()),pairs=len(d['pair']),
                     conc_max_by_quarter=h(d['conc']),tail_max_by_quarter=h(d['tail']))
    out.write(json.dumps(rec)+'\n'); out.flush()
    print(json.dumps(rec),flush=True)
