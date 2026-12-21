import sys; sys.path.insert(0,'.')
import levelsim as LS
prev=[None]
def log(r,s,g):
    if r<1097700: return
    f=LS.fmt(g); tl=' '.join(f.split()[-8:]); sk=' '.join(x.split('^')[0] for x in f.split()[-8:])
    if sk!=prev[0] : print(r,'%.4e'%s,'...',tl,flush=True); prev[0]=sk
    if r>3235700: raise SystemExit
LS.run(1e300,wall=250,log=log)
