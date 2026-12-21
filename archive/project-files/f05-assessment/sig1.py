import sys, json; sys.path.insert(0,'.')
import f05_run
m=sys.argv[1]; N=float(sys.argv[2])
h,_,_=f05_run.run(m,N)
print(json.dumps(dict(m=m,top=[x[2] for x in h.top],nf=len(h.fev),halt=h.halted)))
