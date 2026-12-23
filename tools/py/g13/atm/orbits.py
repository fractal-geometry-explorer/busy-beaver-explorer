"""Orbits of many small round starts, with atm.cpp (compiled here with g++): every start is run for a number of
rounds (or a cap on moves).  Counts the starts that leave the rules, the starts that reach a round start with a later
block below 3, and the least stretches and runs met.

Starts: all [a, b] with a <= N2 and lo <= b <= N2, all [a, b, c] with a <= N3 and lo <= b, c <= N3, and N4 random
starts of 4 to 6 blocks up to 40 (later blocks from lo, default 3).

usage: orbits.py <0|1> <rounds> <max moves> <N2> <N3> <N4> [lo]"""
import sys,subprocess,random,collections,re
import os
import tempfile
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
EXE = os.path.join(tempfile.gettempdir(), 'g13_atm_orbits_%d' % os.getuid())
mi=sys.argv[1]; R=sys.argv[2]; MV=sys.argv[3]; N2=int(sys.argv[4]); N3=int(sys.argv[5]); N4=int(sys.argv[6]); LO=int(sys.argv[7]) if len(sys.argv)>7 else 3
def one(B0):
    out=subprocess.run([EXE,mi,R,R,MV,','.join(map(str,B0))],capture_output=True,text=True).stdout
    deg=[l for l in out.splitlines() if 'DEGEN' in l]
    m=re.search(r'min middle block (\d+), min last block (\d+) \(round starts\)',out) or re.search(r'min middle block at a round start (\d+), min last block (\d+)',out)
    sr=re.search(r'moves by the short-run rules: (\d+)',out)
    rd=re.search(r'chains of consecutive quarter rounds, length:count (.*)',out)
    nr=sum(int(x.split(':')[0] or 0)*0+int(x.split(':')[1]) for x in rd.group(1).split()) if rd else 0
    w0=re.search(r'min first block at a sub-opening (\d+), min odd stretch (\d+), min run opened (\d+)',out)
    w=tuple(map(int,w0.groups())) if w0 else None
    ic=re.search(r'inner blocks crossed: of 2 cells (\d+), of 4 cells (\d+)',out)
    w=(w or (0,0,0))+(int(ic.group(1)),int(ic.group(2)))
    return B0,(deg[0][:150] if deg else None),int(m.group(1)),int(m.group(2)),int(sr.group(1)),nr,w
if __name__=="__main__":
    subprocess.run(["g++", "-O2", "-o", EXE, os.path.join(HERE, "atm.cpp")], check=True)
    random.seed(11)
    starts=[[a,b] for a in range(1,N2+1) for b in range(LO,N2+1)]+[[a,b,c] for a in range(1,N3+1) for b in range(LO,N3+1) for c in range(LO,N3+1)]
    starts+=[[random.randint(1,40)]+[random.randint(LO,40) for _ in range(random.choice([3,4,5]))] for _ in range(N4)]
    c2=c4=n2=n4=0; e4=[]
    hs=collections.Counter(); ho=collections.Counter(); hr=collections.Counter(); odd3=[]
    exits=collections.Counter(); ex={}; minmid=1<<62; minlast=1<<62; small=[]; used=0; few=0; tot=0
    with Pool(4) as p:
        for B0,deg,mm,ml,sr,nr,w in p.imap_unordered(one,starts,chunksize=50):
            tot+=nr
            if w:
                c2+=w[3]>0; c4+=w[4]>0; n2+=w[3]; n4+=w[4]
                if w[4]>0 and len(e4)<8: e4.append((B0,w[4]))
                hs[min(w[0],9)]+=1; ho[min(w[1],9)]+=1; hr[min(w[2],9)]+=1
                if w[1]<=3 and len(odd3)<6: odd3.append((B0,w))
            if deg:
                k=re.sub(r'\d+','#',deg)[:80]; exits[k]+=1; ex.setdefault(k,(B0,deg))
            if mm<3 or ml<3: small.append((B0,mm,ml))
            minmid=min(minmid,mm); minlast=min(minlast,ml); used+=sr>0
            if nr<int(R)//2: few+=1
    print('machine',mi,'starts',len(starts),'rounds',R,'max moves',MV,'later blocks from',LO)
    print('rounds',tot,'| starts that leave the rules:',sum(exits.values()),'| starts using a short-run rule:',used,'| starts with fewer than half the rounds (move cap):',few)
    for k,v in exits.most_common(): print('   ',v,k,ex[k])
    print('least middle block at a round start',minmid,'least last block',minlast,'|','starts with a later block below 3 at some round start:',len(small),small[:8])
    print('starts by least first block at a sub-opening (9 = 9 or more):',sorted(hs.items()))
    print('starts by least odd stretch crossed:',sorted(ho.items()))
    print('starts by least run opened:',sorted(hr.items()))
    print('examples with an odd stretch of at most 3:',odd3)
    print('starts that cross an inner block of 2:',c2,'(crossings',n2,'); an inner block of 4:',c4,'(crossings',n4,')',e4)
