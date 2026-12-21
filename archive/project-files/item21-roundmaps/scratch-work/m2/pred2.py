import sys,re
sys.path.insert(0,'/mnt/project-files/item21-roundmaps/scratch-work/m2')
from pred import run, endsw
ORIG=re.compile(r'^(01)*(110(01)*)*0*$')
def sw(t,h,q,lo,hi):
    if q not in 'DBF' or h>hi: return False
    r=''.join(map(str,t[h:hi+1]))
    return bool(ORIG.match(r))
P=[('SW',sw),('R',lambda t,h,q,lo,hi: h>hi and q=='D')]
run(list(map(int,sys.argv[1:])),P)
