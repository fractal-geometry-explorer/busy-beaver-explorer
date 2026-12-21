import sys,re
prev=None
for line in sys.stdin:
    head,_,w=line.partition(': ')
    w=w.strip()
    m=re.match(r'0(?:10)*',w); n=(m.end()-1)//2; c=w[m.end():]
    if len(sys.argv)>1:
        key=c[int(sys.argv[1]):]
        if key==prev: continue
        prev=key
    print(head.split()[1], n, c)
