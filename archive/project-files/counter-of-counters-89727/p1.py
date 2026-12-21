from sim import *
import re
NAME={(2,5):'a',(2,1):'b',(3,4):'c',(4,3):'d',(2,2):'W'}
def toks(cells):
    cells=cells.lstrip('0')
    if len(cells)%2: cells='0'+cells
    syms=[cells[i:i+2] for i in range(0,len(cells),2)]
    out=[];i=0
    while i<len(syms):
        p=q=0
        while i<len(syms) and syms[i]=='01': p+=1;i+=1
        while i<len(syms) and syms[i]=='11': q+=1;i+=1
        if p==q==0: out.append(syms[i]);i+=1
        else: out.append(NAME.get((p,q),'%d.%d'%(p,q)))
    # compress W
    r=[]
    for t in out:
        if t=='W' and r and r[-1].startswith('W'): r[-1]='W%d'%(int(r[-1][1:] or 1)+1)
        elif t=='W': r.append('W1')
        else: r.append(t)
    return ' '.join(r)
m=TM(); 
import sys
N=int(float(sys.argv[1]))
while m.n<N or not m.isBright(): m.step()
a,b=m.ends()
print(m.n, toks(''.join(map(str,m.tape[a:b+1]))))
# trace one pass: print tape at every turn
lastd=None; prevp=m.p
start=m.n
while True:
    p0=m.p; m.step(); d=m.p-p0
    if m.isBright(): break
a,b=m.ends(); print(m.n, toks(''.join(map(str,m.tape[a:b+1]))))
