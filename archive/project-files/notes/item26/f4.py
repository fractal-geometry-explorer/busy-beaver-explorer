import sys
sys.path.insert(0,'/mnt/project-files/notes/item26')
from fit import tau
for s in range(1,int(sys.argv[1])+1):
    m=1<<(s-1)
    print(s, ' '.join(f"{a}{b}" for a,b in (tau(s,c,'A',4) for c in range(m))))
