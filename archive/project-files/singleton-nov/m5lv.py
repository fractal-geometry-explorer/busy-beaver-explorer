import sys,collections
for l in sys.stdin:
    if '|' not in l: print(l.strip()); continue
    h,r=l.split('|',1)
    runs=[tuple(map(int,x.split('.'))) for x in r.split()]
    c=collections.Counter(a for a,b in runs if b==2)
    lv=' '.join('%d:%d'%(k,c[k]) for k in sorted(c) if c[k]>=2 and k%6==1)
    odd=' '.join(str(a)+'.'+str(b) for a,b in runs if not (b==2 and c[a]>=2 and a%6==1))
    print(h.split()[0],lv,' | ',odd[:120])
