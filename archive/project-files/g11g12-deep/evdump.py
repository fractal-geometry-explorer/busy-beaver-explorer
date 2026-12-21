import sys; sys.path.insert(0,'.')
from chain2 import Engine
m=sys.argv[1]; tmax=float(sys.argv[2]); out=open(sys.argv[3],'w')
e=Engine(m)
orig=e.step_engine
def se():
    ok=orig()
    if ok:
        tape=e.tape; h=e.h; f=min(min(tape),h); l=max(max(tape),h)
        out.write('%d %d %d %s\n'%(e.t,h-f,e.q,''.join(str(tape.get(x,0)) for x in range(f,l+1)))); out.flush()
    return ok
e.step_engine=se
print(e.run(int(tmax)), e.t, e.halted)
