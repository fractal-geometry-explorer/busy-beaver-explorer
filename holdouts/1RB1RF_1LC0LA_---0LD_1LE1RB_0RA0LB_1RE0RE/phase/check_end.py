"""Check the end of the exact run with the token rules (macro.py) instead of the phase rule (engine.cpp).
   python3 check_end.py before.txt n [after.txt]
before.txt is a state written by `engine ... dump` at some phase p. The token rules run it for n phases, or to the halt;
with after.txt (the engine's state at phase p + n) the two lists are compared number by number."""
import sys,time
sys.dont_write_bytecode=True
from macro import start
def load(fn):
    f=open(fn);p,n=map(int,f.readline().split());w=[]
    for i in range(n):
        a,b=f.readline().split();w.append(['A',int(a,16)])
        if i<n-1: w+=[['B',int(b[1:],16) if b[0]=='w' else int(b)],['x',1]]
    return p,w+[[q[0],int(q[1:])] for q in f.readline().split()]
p,w=load(sys.argv[1]);n=int(sys.argv[2]);m=start(w);t=time.time()
for i in range(n):
    r=m.phase(10**9)
    if type(r) is str: print(f'{r} in the phase after phase {p+i}');break
    print(f'phase {p+i+1}: {len(r)} words, first number {r[0][1].bit_length()} bits, {time.time()-t:.0f} s',flush=True)
else:
    if len(sys.argv)>3:
        q,v=load(sys.argv[3]);print('same list as the engine:',q==p+n and v==r)
