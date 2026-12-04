import sys, subprocess, time
from cegar import run
m=sys.argv[1]; budget=float(sys.argv[2]) if len(sys.argv)>2 else 100
t0=time.time()
def occ(*a): return subprocess.run(['./occ']+[str(x) for x in a],capture_output=True,text=True).stdout
for k in range(8):
    for rl in range(9):
        for rr in range(9):
            x=occ(m,k,rl,rr,'X',60,2000000)
            if x.startswith('HALT_X'): continue
            if occ(m,k,rl,rr,'T',60,2000000).startswith('PROVED'):
                print('menu',k,rl,rr); print('result NONHALT'); sys.exit()
for n,k in [(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1),(3,2),(3,3),(4,1)]:
    left=budget-(time.time()-t0)
    if left<=1: break
    r=run(m,k,n,40,10**9,min(left,budget/4))
    print('cegar',n,k,r[0],r[1],len(r[2]))
    if r[0]=='PROVED': print('result NONHALT'); sys.exit()
print('result UNKNOWN')
