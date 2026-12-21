import sys; sys.path.insert(0,'.')
import levelsim as LS
last=[None]; gens=[]
def log(r,s,g):
    # generation boundary: marker at the generator = no '1'/'0' cell item after the leading "1 0" before first D? use fmt length drop
    f=LS.fmt(g)
    last.append((r,s,f)); del last[:-3]
    if f.count(' 0 ')+f.count(' 1 ')==0 or ('[t^13 D]' not in f and r>100):
        gens.append((r,s,f))
LS.run(1e300,wall=float(sys.argv[1]),log=log)
prev=None
for r,s,f in gens:
    k=f[:60]
    if prev is None or r-prev>1000: print(r,'%.3e'%s,f[:700]); print()
    prev=r
