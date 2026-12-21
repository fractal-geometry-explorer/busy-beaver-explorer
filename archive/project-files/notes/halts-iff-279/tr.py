from sim import *
import sys
def trace(runs):
    cells=tape_from_runs(runs)
    # position -> label run index
    lab={}
    p=1
    for i,r in enumerate(runs):
        for j in range(r): lab[p+j]=f"r{i}.{j}"
        lab[p+r]=f"s{i}"; p+=r+1
    tape=dict(enumerate(cells)); pos=0; st='D'; lo=0; out=[]; prev=None
    for step in range(100000):
        b=tape.get(pos,0); t=T[(st,b)]
        if t is None: out.append(('HALT',pos)); break
        w,d,ns=t; tape[pos]=w; pos+=d; st=ns
        if pos<lo:
            lo=pos
            if st=='D': break
        L=lab.get(pos, 'L' if pos<1 else 'R')
        if L.startswith('s') or L in('L','R'): out.append(f"{st}@{L}{'>' if d>0 else '<'}")
    return out
print(' '.join(trace(list(map(int,sys.argv[1:])))))
