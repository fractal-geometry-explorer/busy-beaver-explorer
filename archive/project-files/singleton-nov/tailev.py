import sys,re
sys.path.insert(0,'/mnt/project-files/singleton-nov')
from tokrle import tokrle
K=int(sys.argv[1]); prev=None; pl=None
for l in sys.stdin:
    if '|' not in l: print(l.strip());continue
    h,r=l.split('|',1)
    t=tokrle(r.split(),4)
    key=tuple(re.sub(r'x\d+','x',x) for x in t[-K:])
    if key!=prev:
        if pl: print('  ',pl)
        print('->',h.split()[0],' '.join(t[-K:]))
    prev=key; pl=h.split()[0]+' '+' '.join(t[-K:])
