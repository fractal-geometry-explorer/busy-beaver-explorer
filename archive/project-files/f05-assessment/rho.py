import sys; sys.path.insert(0,'.')
import f05_run
m=sys.argv[1]; N=float(sys.argv[2])
h,_,_=f05_run.run(m,N)
best=[]
for i,(s,p,l) in enumerate(h.top):
    if i<8: continue
    k=len(l)
    for j in range(2,k-1):
        d=l[j]-5*l[j-1]
        rho=abs(d)/l[j-1] if l[j-1] else 99
        rho2=abs(d)/max(1,l[j])
        best.append((rho,i,j,k,l[j-1],l[j]))
best.sort()
for b in best[:15]: print("%.5f"%b[0], b[1:4], b[4],b[5])
