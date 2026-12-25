import sys
def full(t):
    L=t.strip().split('\n');p,n=map(int,L[0].split());w=[]
    for i in range(n):
        a,b=L[1+i].split();w.append(('A',int(a,16)))
        if i<n-1: w+=[('B',int(b[1:],16) if b[0]=='w' else int(b)),('x',1)]
    w+=[(q[0],int(q[1:])) for q in L[1+n].split()]
    return p,w
a=full(open(sys.argv[1]).read());b=full(sys.stdin.read())
print(a==b,a[0],len(a[1]),len(b[1]),[i for i,(x,y) in enumerate(zip(a[1],b[1])) if x!=y][:5])
