import sys,ast,collections
sys.path.insert(0,'/mnt/project-files/notes/item26')
from trans import trans
rows=[]
for line in open('/mnt/project-files/notes/item26/drv2.txt'):
    a=line.split(None,2); par=int(a[0]); bits=a[1]; d=ast.literal_eval(a[2])
    if len(d)!=1: continue
    v0=list(d)[0]; j=len(bits); dd=int(bits,2) if bits else 0
    P=dd+2**j-1; n=2*P+par
    rows.append((j,n,v0))
rows=[r for r in rows if r[0]<=9]
print(len(rows))
def tau(s,k,form,v):
    r=trans(s,0,k,form,v); return r[1] if isinstance(r[0],int) else None
res=[]
for ds in (-1,0,1):
  for cname,cf in [('P',lambda n:n//2),('P+1',lambda n:n//2+1),('P-1',lambda n:n//2-1),('n',lambda n:n),('n+1',lambda n:n+1)]:
    for form,v in [('v',1),('v',2),('v',3),('A',4)]:
        ok=0; bad=0
        for j,n,v0 in rows:
            s_=j+ds
            if s_<1: bad+=1; continue
            m=1<<(s_-1); k=cf(n)%m+2*m
            out=tau(s_,k,form,v)
            if out and out[1]==v0: ok+=1
            else: bad+=1
        res.append((ok,bad,ds,cname,form,v))
for r in sorted(res,reverse=True)[:8]: print(r)
