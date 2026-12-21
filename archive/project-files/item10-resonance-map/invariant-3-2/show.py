# run a sweep-start tape given in block notation and print block lists at each emission / every sweep start
import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE/py')
from emap import tape_of, cycle, blocks_of, fmt
def run(bl, ncyc=400, every=False, width=90):
    t,p0=tape_of(bl,60); t=t+[0]*20000; p=p0+1
    for c in range(ncyc):
        r,n,p=cycle(t,p)
        if r is None: print('HALT at cycle',c); return
        b=blocks_of(t,p-1)
        s=fmt(b)
        if every or s.startswith('42'): print(c+1, s[:width])
if __name__=='__main__':
    spec=sys.argv[1]  # e.g. "4,2,D11,1,D8,1,..."
    bl=[]
    for x in spec.split(','):
        bl.append(('D',int(x[1:])) if x[0]=='D' else int(x))
    run(bl, int(sys.argv[2]) if len(sys.argv)>2 else 400, len(sys.argv)>3)
