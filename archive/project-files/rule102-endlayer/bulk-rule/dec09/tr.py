from load import *
import sys
M=FastModel(MACHINES[0])
def path(t,D):
    # DFS for a halting parity path
    if D==0: return None
    U=M.G(t)
    if isinstance(U,str): return [fmt(t)+'  => '+U]
    for y in (0,1):
        v=split(U,y)
        if (1,0) in v or (2,0) in v:
            p=path(v,D-1)
            if p: return [fmt(t)+f'  --G--> {fmt(U)}  (y={y})']+p
    return None
for s in sys.argv[1:]:
    print('\n'.join(path(parse(s),8) or ['none'])); print()
