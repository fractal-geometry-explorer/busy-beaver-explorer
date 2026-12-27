import collections,sys,json
K=int(sys.argv[1]) if len(sys.argv)>1 else 8
def grams(m,rev=False):
    c=collections.Counter()
    for line in open(f'tapes/{m}.txt'):
        t=line.strip()
        if not t or t.startswith(('HALT','EDGE')): continue
        if rev: t=t[::-1]
        for i in range(len(t)-K+1): c[t[i:i+K]]+=1
    return c
new=[l.split()[0] for l in open('newdec.txt')]
PR=dict(zip(new,['157','157','157','158','158','159','156','137','53','66','92','102','106']))
op=open('open460.txt').read().split()
D={(m,r):grams(m,r) for m in new for r in (0,1)}
out=[]
for o in op:
    g=grams(o); tot=sum(g.values())
    if not tot: continue
    for (m,r),d in D.items():
        ds=set(d); os_=set(g)
        wc=sum(v for k,v in g.items() if k in ds)/tot          # open occurrences covered by decided kgrams
        dt=sum(d.values()); wd=sum(v for k,v in d.items() if k in os_)/dt
        jac=len(ds&os_)/len(ds|os_)
        out.append((round(min(wc,wd),4),round(wc,4),round(wd,4),round(jac,3),len(os_),len(ds),PR[m],m,r,o))
out.sort(reverse=True)
json.dump(out,open(f'kg{K}.json','w'))
for x in out[:40]: print(*x)
