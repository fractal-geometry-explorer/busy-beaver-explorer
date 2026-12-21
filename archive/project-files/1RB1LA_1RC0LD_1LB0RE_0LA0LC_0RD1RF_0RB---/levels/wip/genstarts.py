import sys; sys.path.insert(0,'.')
import levelsim as LS
def log(r,s,g):
    f=LS.fmt(g)
    if f.startswith('t^10 D') and ' 1 ' not in f+' ' and ' 0 ' not in f+' ':
        print(r,'%.4e'%s,f[:600],flush=True)
LS.run(1e300,wall=float(sys.argv[1]),log=log)
