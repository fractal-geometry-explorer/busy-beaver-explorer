import sys, re; sys.path.insert(0,'.'); sys.path.insert(0,'/home/user/work/fs')
import msim
from msim import *
from glue import ischeck_sym
from fparse import frames, enc
from collections import Counter
def rle_right(ri, n=6):
    s,vals=enc(ri,BIG=1)
    out=[]; vi=0; i=0
    # turn into runs of 0 and 1 cell counts
    cells=[]
    for ch in s:
        if ch in 'OTZU':
            v=vals[vi]; vi+=1
            w={'O':'11','T':'10','Z':'00','U':'01'}[ch]
            if w in ('11','00'): cells.append((w[0],2*v))
            else: cells.append(('alt',v))
        else: cells.append((ch,1))
        if len(cells)>40: break
    runs=[]
    for c,k in cells:
        if c=='alt': runs.append(('A',k)); continue
        if runs and runs[-1][0]==c: runs[-1]=(c,runs[-1][1]+k)
        else: runs.append((c,k))
    return runs[:n]
def view(c):
    li,ri=norm(c)
    fr,tail=frames(li)
    return [f for _,f in fr[-3:]], tail, rle_right(ri)
s=Sim(); prev=None; shapes=Counter(); ex={}
N=float(sys.argv[1])
while s.steps<N:
    c=s.c
    if ischeck_sym(c):
        st='ABCDEF'[c.state]
        v=view(c)
        if jump(s):
            if prev is not None:
                (pf,pt,pr),pst=prev
                f,t,r=v
                key=(pst,len(pf),pt[:8],tuple(x[0] for x in pr), st,len(f),t[:8],tuple(x[0] for x in r))
                shapes[key]+=1; ex.setdefault(key,(prev,(v,st)))
            prev=(view(s.c),'J')
            continue
    s.move()
print(len(shapes),'shapes over',sum(shapes.values()),'transitions')
for k,n in shapes.most_common(12): print(n,k)
