"""Automaton that remembers the last M cells: g2d.py M windows.txt ... > dfa.txt  (windows from grams.c); unseen windows go to a sink."""
import sys
M=int(sys.argv[1]);W={int(l) for f in sys.argv[2:] for l in open(f)}|{0}
mask=(1<<M)-1; idx={0:0}; q=[0]; out=[]; J=None
i=0; order=[0]; trans=[]
while i<len(order):
    x=order[i];i+=1;r=[]
    for b in(0,1):
        y=None if x is None else ((x<<1|b)&mask)
        if y not in W: y=None
        if y not in idx: idx[y]=len(order);order.append(y)
        r.append(idx[y])
    trans.append(r)
print(len(trans)); [print(*r) for r in trans]
