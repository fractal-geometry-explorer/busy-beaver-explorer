import sys
sys.path.insert(0,'/mnt/project-files/notes/item26')
from fit import tau, fit
s=int(sys.argv[1]); m=1<<(s-1)
for c in range(m):
    fv=fit([(v,tau(s,c,'v',v)) for v in range(1,33)])
    fa=fit([(v,tau(s,c,'A',v)) for v in range(4,36,4)])
    print(s, bin(c)[2:].zfill(s-1), fv, fa)
