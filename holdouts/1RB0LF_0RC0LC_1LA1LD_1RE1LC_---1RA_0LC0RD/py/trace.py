import sys
sys.path.insert(0,__file__.rsplit('/',1)[0])
from sim import T
# run to time t0 then print local window snapshots every step for k steps
t0=int(sys.argv[1]); k=int(sys.argv[2]); W=int(sys.argv[3]) if len(sys.argv)>3 else 30
tape={}; p=0; s='A'
for t in range(t0+k):
    if t>=t0:
        print(t, s, ''.join(('['+str(tape.get(i,0))+']') if i==p else str(tape.get(i,0)) for i in range(p-W,p+W)))
    b=tape.get(p,0); w,d,ns=T[(s,b)]; tape[p]=w; p+=d; s=ns
