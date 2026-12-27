"""DFA reading a half tape from the far (blank) end: remembers the last r complete runs and the current run,
each as (symbol, length class); class = n if n < c else c + (n - c) % m.  usage: rundfa.py r c m > dfa"""
import sys
r,c,m=map(int,sys.argv[1:4])
def cls(n): return n if n<c else c+(n-c)%m
def nxt(n):  # successor length class
    return n+1 if n+1<c else c+((n+1-c)%m) if n<c else c+((n-c+1)%m)
def step(x,b):
    if x==('z',):
        return x if b==0 else ((),(1,cls(1)))
    hist,(s,n)=x
    if b==s: return (hist,(s,nxt(n)))
    hist=(hist+((s,n),))[-r:] if r>0 else ()
    return (hist,(b,cls(1)))
st={('z',):0}; q=[('z',)]; D=[]
i=0
while i<len(q):
    x=q[i]; row=[]
    for b in (0,1):
        y=step(x,b)
        if y not in st: st[y]=len(q); q.append(y)
        row.append(st[y])
    D.append(row); i+=1
print(len(D))
for a,b in D: print(a,b)
