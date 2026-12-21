import sys
sys.path.insert(0,'/mnt/project-files/singleton-nov')
from tokrle import tokrle
K=int(sys.argv[1])
for l in sys.stdin:
    if '|' not in l: print(l.strip());continue
    h,r=l.split('|',1)
    t=tokrle(r.split(),4)
    print(h.split()[0],len(t),' '.join(t[-K:]))
