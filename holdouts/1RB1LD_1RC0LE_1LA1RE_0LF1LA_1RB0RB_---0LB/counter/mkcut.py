"""Cut-reserve starting tapes: run the real counter (from turn 1000) until it first reaches k blocks, then shorten
the reserve (011)^k to r units, keeping the counter and the fixed left part as they are. The block of ones is
written short (same length mod 6); the true N and step count go on the second line for fastturn.

usage: python3 mkcut.py 50,51,52 0,5 OUTDIR
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from engine import *
sym={6:'a',7:'b',0:'_'}
def Wd(bl): return ''.join(sym.get(x,'?') for x in bl)
lines=open(os.path.join(HERE,'dumps.txt')).read().split('\n')
T,S,N,bl=load_dump(lines[0],margin=0)
K=len(bl); k=1; ph=N%6
k0s=[int(x) for x in sys.argv[1].split(',')]; rs=[int(x) for x in sys.argv[2].split(',')]
for k0 in k0s:
    while k<=k0:
        sid=from_blocks(bl[K-k:]); nsid,ph,st=run(k,sid,ph)
        six=st[1]*N+st[2]; S+=six//6; N+=3*st[0]; T+=st[0]
        bl=bl[:K-k]+to_blocks(nsid); k+=1
    w=Wd(bl); pi=w.index('a'*14+'b')+15
    j=pi
    while bl[j]==6: j+=1
    res=j-pi
    for r in rs:
        cut=res-r
        nb=bl[:pi]+bl[pi+cut:]
        cells=''.join(map(str,blocks_to_cells(nb)))
        # leading blank of the word: the dump's word starts at mn-? ; keep 60 blank cells
        cells=cells.lstrip('0')
        ns=30+((N-30)%6); s='0'*60+cells+'1'*ns+'0'
        fn=os.path.join(sys.argv[3],'init_k%d_r%d.txt'%(k0,r))
        open(fn,'w').write(s+'\n%d C %d %d\n'%(len(s)-1,N,S))
        print(fn,'turns',T,'steps %.3e'%S,'reserve',res,'->',r)
