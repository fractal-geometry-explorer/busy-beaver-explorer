import sc, sys, pickle, os, collections
from fam import name
Kh=int(sys.argv[1]); n0=int(sys.argv[2]); n1=int(sys.argv[3]); part=int(sys.argv[4]); nparts=int(sys.argv[5])
pk=sc.HERE+'harvest_%d.pkl'%Kh
H=pickle.load(open(pk,'rb'))
for n in range(n0,n1,2):
    if (n//2)%nparts!=part: continue
    r=sc.end_even(n,H,12)
    print(n, r[0], name(r[-1]) if r[0]=="EPOCH" else "", r[2] if r[0]=="EPOCH" else "", flush=True)
