"""One round from every small round start with later blocks of at least 3, with atm.cpp (compiled here with g++).
First table: the result (ok: the next round start again has later blocks of at least 3; notI: it has a later block
of 1 or 2; exit: a move outside the rules; halt: a crossing into a block of one cell on the twin; capped: the round
does not end within 300,000 moves) against whether the first sweep crosses an inner block of 4.  Second table: for
the starts that cross none, whether the next round start crosses one.

usage: onemap.py <0|1> <largest block> <most blocks>"""
import sys,subprocess,itertools,collections,re
import os
import tempfile
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
EXE = os.path.join(tempfile.gettempdir(), 'g13_atm_orbits_%d' % os.getuid())
mi=sys.argv[1]; V=int(sys.argv[2]); K=int(sys.argv[3])
def one(B0):
    out=subprocess.run([EXE,mi,'1','0','300000',','.join(map(str,B0))],capture_output=True,text=True).stdout
    d=re.search(r'DEGENERATE (.*?) at round',out)
    if d: return B0,('halt' if 'cross into' in d.group(1) else 'exit:'+d.group(1)),None
    b=re.search(r'^blocks: (.*)$',out,re.M); e=re.search(r'END rounds (\d+)',out)
    if not e or int(e.group(1))<2: return B0,'capped',None
    B=list(map(int,b.group(1).split()))
    return B0,('ok' if all(x>=3 for x in B[1:]) else 'notI'),B
def feat(B):
    # blocks crossed by the first sweep: B[0] odd, then stretches B[i]-1 odd
    p=0; s=B[0]
    while s%2==1 and p<len(B)-1: p+=1; s=B[p]-1
    inner4=[j for j in range(1,p) if B[j]==4]   # crossed inner blocks of 4
    return p,bool(inner4)
if __name__=="__main__":
    subprocess.run(["g++", "-O2", "-o", EXE, os.path.join(HERE, "atm.cpp")], check=True)
    starts=[]
    for k in range(2,K+1):
        starts+= [list(t) for t in itertools.product(range(1,V+1),*[range(3,V+1)]*(k-1))]
    tab=collections.Counter(); ex={}
    with Pool(4) as p:
        for B0,res,B in p.imap_unordered(one,starts,chunksize=200):
            f=feat(B0)[1]; r=res if not res.startswith('exit') else 'exit'
            tab[(r,f)]+=1
            if r!='ok' and len(ex.setdefault((r,f),[]))<6: ex[(r,f)].append((B0,B if B else res))
    print('machine',mi,'all starts with 2 to',K,'blocks, first 1..%d, later 3..%d:'%(V,V),len(starts))
    for k,v in sorted(tab.items()): print('  ',k,v,ex.get(k,'')[:6] if k[0]!='ok' else '')
    # second table: starts in J (no crossed inner 4) by whether the image is in J
    print('images of the starts that do not cross an inner block of 4:')
    t2=collections.Counter(); ex2={}
    with Pool(4) as p:
        for B0,res,B in p.imap_unordered(one,[s for s in starts if not feat(s)[1]],chunksize=200):
            if res!='ok': t2[res]+=1; continue
            k='image crosses an inner 4' if feat(B)[1] else 'image in J'
            t2[k]+=1
            if k!='image in J' and len(ex2.setdefault(k,[]))<10: ex2[k].append((B0,B))
    print('  ',dict(t2)); print('  ',ex2)
