import sys
W=int(sys.argv[1]) if len(sys.argv)>1 else 60
for line in sys.stdin:
    p=line.split()
    if len(p)<3: continue
    r=[int(x) for x in p[2:]]
    s=''.join('1'*((x-2)//3)+'0' if (x-2)%3==0 else '[%d]'%x for x in r)
    print('%10s %5s %s'%(p[0],p[1],s[-W:].rjust(W)))
