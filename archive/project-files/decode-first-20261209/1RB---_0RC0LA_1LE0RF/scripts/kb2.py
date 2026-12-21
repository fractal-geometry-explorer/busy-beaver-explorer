import sys,re
for line in sys.stdin:
    p=line.split()
    if len(p)<3: continue
    r=[int(x) for x in p[2:]]
    s=''.join('1'*((x-2)//3)+'0' if (x-2)%3==0 else '[%d]'%x for x in r)
    # compress (10)^n and (01)^n
    s=re.sub(r'(?:10){6,}',lambda m:'(10)^%d '%(len(m.group(0))//2),s)
    print('%10s %5s %s'%(p[0],p[1],s))
