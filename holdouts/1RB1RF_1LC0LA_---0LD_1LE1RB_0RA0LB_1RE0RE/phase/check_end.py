"""Check the end of the exact run with the token rules (macro.py) instead of the phase rule (engine.cpp).
   python3 check_end.py before n [after ...]
before is a state at some phase p: a text file written by `engine ... dump`, or a saved state (the name without its .000, .001 ...).
The token rules run it for n phases, or to the halt. Each state named in after is compared number by number when its phase is reached."""
import os,struct,sys,time
sys.dont_write_bytecode=True
from macro import start
class Parts:                                      # the files name.000, name.001, ... read as one
    def __init__(s,name): s.name=name;s.i=0;s.next()
    def next(s): s.f=open(f'{s.name}.{s.i:03d}','rb');s.i+=1
    def get(s,n):
        out=[]
        while n:
            c=s.f.read(n);out.append(c);n-=len(c)
            if n: s.next()
        return b''.join(out)
    def u64(s,n): return struct.unpack(f'<{n}Q',s.get(8*n))
def load_saved(name):
    f=Parts(name);h=f.u64(8);w=[]
    if h[0]!=0x4337454E47303031: sys.exit('not a saved state')
    for i in range(h[2]):
        n,lo,hi,wide=f.u64(4);w.append(['A',int.from_bytes(f.get(8*n),'little')]);b=lo|hi<<64
        if wide: b=int.from_bytes(f.get(8*(wide-1)),'little')
        if i<h[2]-1: w+=[['B',b],['x',1]]
    for i in range(h[3]): c,lo,hi=f.u64(3);w.append([chr(c),lo|hi<<64])
    return h[1],w
def load(fn):
    if os.path.exists(fn+'.000'): return load_saved(fn)
    f=open(fn);p,n=map(int,f.readline().split());w=[]
    for i in range(n):
        a,b=f.readline().split();w.append(['A',int(a,16)])
        if i<n-1: w+=[['B',int(b[1:],16) if b[0]=='w' else int(b)],['x',1]]
    return p,w+[[q[0],int(q[1:])] for q in f.readline().split()]
def end(w): return ' '.join(c+str(n) for c,n in w[-24:] if n<10**20)
if __name__=='__main__':
    p,w=load(sys.argv[1]);n=int(sys.argv[2]);after=list(sys.argv[3:]);t=time.time()
    print(f'phase {p}: {len(w)} words, end {end(w)}',flush=True);m=start(w);del w
    for i in range(n):
        r=m.phase(10**9)
        if type(r) is str: print(f'{r} in the phase after phase {p+i}, {time.time()-t:.0f} s');break
        print(f'phase {p+i+1}: {len(r)} words, first number {r[0][1].bit_length()} bits, {time.time()-t:.0f} s, end {end(r)}',flush=True)
        for a in after:
            q,v=load(a)
            if q==p+i+1: print(f'same list as {a}:',v==r,flush=True)
            del v
