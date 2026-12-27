#!/usr/bin/env python3
"""The counter list at the start of each linear regime, from the exact simulator c/accbig.c.

  python3 lists.py run 1950        the lists of the first 1,950 regimes of the real run (large counters as e<digits-1>)
  python3 lists.py epochs 60       random lists at the moment the slow counter runs out: 14 regimes each, count the halts
"""
import os,random,re,subprocess,sys,tempfile
from multiprocessing import Pool
M="1RB1RD_1LC0RD_0LE1RD_1RA0RB_---1LF_1RA0LF"
HERE=os.path.dirname(os.path.abspath(__file__))
S='001010000'
FIRST=['000','00000','000001010000','0001010000','01011']   # what can stand between the bulk and the first counter
PREFIX="000 101101101101 01010 000000000 101101010100001010 000000 01010"
def items(tp):
    tp=tp.split('] ',1)[1]
    out=[]
    for m in re.finditer(r"\((\d+)\)\^(\d+) |(\d)",tp):
        if m.group(3): out.append((m.group(3),1))
        else: out.append((m.group(1),int(m.group(2))))
    return out
def lst(tp):
    it=items(tp)
    k=max(range(len(it)),key=lambda i:it[i][1] if len(it[i][0])==11 else -1)
    bulk=it[k][1]; res=[]; # res: ['lit', str] or ['run', length in cells, phase start]
    # represent as segments; run= maximal stretch where s[i+3]==s[i] on pattern 101 rotations, starting at '101101'
    segs=[]
    for w,c in it[k+1:]:
        if len(w)*c<60: segs.append(w*c)
        else:
            assert len(w)%3==0 and w[:3]*(len(w)//3)==w and w[:3] in('101','011','110'),w
            segs.append((w[:3],len(w)*c//3))
    # walk cells; state: current run (phase, cells)
    out=[]; lit=''; run=0  # run cells in pattern 101101..., out list
    pat='101'
    def feedbit(b):
        nonlocal lit,run
        if run:
            if pat[run%3]==b: run+=1
            else:
                r=run//3; rem=run%3; out.append(r); lit=pat[:rem]+b; run=0
        else:
            lit+=b
            if lit.endswith('101101'): out.append(lit[:-6]); lit=''; run=6
    for s in segs:
        if isinstance(s,str):
            for b in s: feedbit(b)
        else:
            w,c=s
            for b in w*3: feedbit(b)
            assert run>=6
            # must stay in phase
            assert ''.join(pat[(run+i)%3] for i in range(3))==w,(w,run)
            run+=3*(c-3)
    if run: out.append(run//3); lit=pat[:run%3]
    return bulk,out,lit.rstrip('0')
def simulate(exe,jumps,init=None,to=600):
    env={"VERB":"1","TAPE":"1"}
    if init: env["INIT"]=init
    try: return subprocess.run([exe,M,"160",str(jumps),"3","11"],env=env,capture_output=True,text=True,timeout=to).stdout
    except subprocess.TimeoutExpired: return None
def word(x): return x if isinstance(x,str) else "101*%d"%x if x>=8 else "101"*x
def epoch(a):
    exe,seed,form=a; r=random.Random(seed); m=r.randrange(9)
    q=[r.choice(FIRST),r.randrange(1000,3000),S,r.randrange(1000,6000),'00',m]
    if form==1: q+=[S,r.randrange(3000,20000),'00',2]
    else: q+=['00',2,S,r.randrange(3000,20000),'0000',2]
    o=simulate(exe,14,PREFIX+" 00000001010*100000 "+" ".join(w for w in map(word,q) if w),20)
    return form,'timeout' if o is None else 'halt' if 'HALT' in o else 'no halt'
if __name__=='__main__':
    n=int(sys.argv[2])
    with tempfile.TemporaryDirectory() as d:
        exe=d+'/accbig'; subprocess.run(['gcc','-O2','-w','-o',exe,HERE+'/../c/accbig.c'],check=True)
        if sys.argv[1]=='run':
            k=0
            for l in simulate(exe,n).split('\n'):
                if l.startswith('J'):
                    k+=1; print(k,*[x if isinstance(x,str) or x<10**7 else 'e%d'%(len(str(x))-1) for x in lst(l)[1]])
        else:
            from collections import Counter
            with Pool(4) as p: R=p.map(epoch,[(exe,s,f) for f in (1,2) for s in range(n)],chunksize=2)
            print(sorted(Counter(R).items()))
