import sys; sys.path.insert(0,'.')
import levelsim as LS
out=[]
def log(r,s,g):
    if r%max(1,r//40)==0 or len(out)<5: out.append((r,s,LS.fmt(g)))
LS.run(1e300,wall=120,log=log)
seen=set()
for r,s,f in out[-60:]:
    print(r,'%.3e'%s,f[:400])
