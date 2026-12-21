import sys; sys.path.insert(0,'/tmp/w')
from leacc import Engine, first_visit
M,LQ,W,R=sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4])
E=Engine(M,LQ,W,T=int(sys.argv[5]) if len(sys.argv)>5 else 16,P=2,maxst=10**8)
c,st=first_visit(E)
for i in range(R):
    r=E.raw(*c)
    if r[0]!='ok': print(i,r); break
    st+=r[2]; c=r[1]
    if i%max(1,R//60)==0 or i>R-5: print(i,st,c[0],c[1],c[2],c[3])
