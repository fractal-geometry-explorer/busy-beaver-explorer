import sys, subprocess, collections
from strip import labels
m=sys.argv[1]; steps=sys.argv[2] if len(sys.argv)>2 else '1000000000'
out=subprocess.run(f"./turns {m} {steps} B | tail -2",shell=True,capture_output=True,text=True).stdout.split('\n')
res={}
nturn=int(subprocess.run(f"./turns {m} {steps} B | wc -l",shell=True,capture_output=True,text=True).stdout)
for l in out:
    p=l.split()
    if len(p)<5: continue
    t=p[-1]; b=labels(t,24); c=collections.Counter(b); n=len(t)
    res[p[0]]=(n,[(w,round(100*v/n)) for w,v in c.most_common() if w and 100*v/n>=4], round(100*c[None]/n))
print(m, 'turns=%d'%nturn, ' '.join(f"{k}:len={v[0]} seas={v[1]} irregular={v[2]}%" for k,v in sorted(res.items())))
