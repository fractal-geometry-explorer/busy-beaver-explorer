import sys,re
ev=int(sys.argv[1]) if len(sys.argv)>1 else 1
for line in sys.stdin:
    if ' R:' not in line: continue
    f=line.split(); rnd=int(f[0])
    if rnd%ev: continue
    r=line.split(' R:')[1]
    out=[]
    for t in r.split():
        m=re.match(r'\((\d+)\)\^(\d+)$',t)
        if m:
            if len(m.group(1))==11: out.append('M%s'%m.group(2))
            else: out.append(m.group(2))
        else: out.append('['+t+']')
    print(rnd,' '.join(out))
