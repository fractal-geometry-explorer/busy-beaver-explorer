import sys
sys.path.insert(0,'/mnt/project-files/singleton-nov')
from tokrle import tokrle
W=int(sys.argv[1]) if len(sys.argv)>1 else 300
for l in sys.stdin:
    if '|' not in l: print(l.strip());continue
    h,r=l.split('|',1)
    print(h.strip(),' '.join(tokrle(r.split(),4))[:W])
