import sys, math, collections
from sea import run
from strip import labels
m=sys.argv[1]
R=run(m,[10**8,3*10**8,10**9])
lens=[len(t) for h,t in R]
expo=math.log(lens[2]/lens[0])/math.log(10)
cov=collections.Counter(); ap=[]; tot=0
for h,t in R:
    b=labels(t,24); tot+=len(t)
    for w,v in collections.Counter(b).items(): cov[w]+=v
    seg=''.join(c if b[i] is None else ' ' for i,c in enumerate(t)); ap.append(seg)
apz=' '.join(ap); aps=[s for s in apz.split() if len(s)>=20]
apstr=''.join(aps)
fz={f:(f in apstr) for f in ['00','000','11111111','0000']}
d1=apstr.count('1')/max(1,len(apstr))
seas=[(w,round(100*v/tot)) for w,v in cov.most_common() if w and 100*v/tot>=3]
print(f"{m} grow=t^{expo:.2f} len1e9={lens[2]} seas={seas} aperiodic={round(100*cov[None]/tot)}% ap_has00={fz['00']} ap_has000={fz['000']} ap_dens1={d1:.2f}")
