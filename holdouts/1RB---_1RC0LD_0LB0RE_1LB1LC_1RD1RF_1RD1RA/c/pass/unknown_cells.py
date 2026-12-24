#!/usr/bin/env python3
"""Run the machine from state B on the 0 in front of a known prefix (in words: a = 10, b = 110, 0, 1); the cells beyond the
prefix are unknown. Prints the step and the configuration at which the head first reads an unknown cell, or a halt before
that. Whatever is printed holds for every tape that starts with the prefix. usage: unknown_cells.py PREFIX..."""
import sys
TM={('A',0):(1,1,'B'),('B',0):(1,1,'C'),('B',1):(0,-1,'D'),('C',0):(0,-1,'B'),('C',1):(0,1,'E'),('D',0):(1,-1,'B'),('D',1):(1,-1,'C'),('E',0):(1,1,'D'),('E',1):(1,1,'F'),('F',0):(1,1,'D'),('F',1):(1,1,'A')}
W={'a':'10','b':'110','0':'0','1':'1'}
def tok(bits):
    o='';i=0
    while i<len(bits):
        if bits.startswith('110',i): o+='b';i+=3
        elif bits.startswith('10',i): o+='a';i+=2
        else: o+=bits[i];i+=1
    import re
    return re.sub(r'(a{4,}|b{4,}|1{4,})',lambda m:m.group(0)[0]+'^%d '%len(m.group(0)),o)
def run(pre,maxsteps=10**6):
    cells=[int(c) for w in pre for c in W[w]]; n=len(cells); t={i+1:c for i,c in enumerate(cells)}; p=0; s='B'
    for st in range(maxsteps):
        if p>n:
            lo=min(t); return 'step %d: %s [%s ?]'%(st,tok(''.join(str(t.get(i,0)) for i in range(lo,n+1))),s)
        rd=t.get(p,0)
        if (s,rd)==('A',1): return 'HALT at step %d'%st
        w,m,s2=TM[(s,rd)]; t[p]=w; p+=m; s=s2
    return 'timeout'
for pre in sys.argv[1:]: print(pre,'->',run(pre))
