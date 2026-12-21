import sys, pickle, os
from lem import *
names=sys.argv[1:] or list(L)
out={}
if os.path.exists('proofs.pkl'): out=pickle.load(open('proofs.pkl','rb'))
for n in names:
    st,en=L[n]
    t=pr(n,st,en)
    if t: out[n]=t
pickle.dump(out,open('proofs.pkl','wb'))
