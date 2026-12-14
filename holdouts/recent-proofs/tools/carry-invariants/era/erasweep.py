"""Closure of the chain grammar under a change of era, checked on every small era-end configuration (an
over-approximation of the reachable ones). For widths (Z, W1, U1, ..., Um), a residue of S mod 3^m and a left counter N,
build the last event of the era (the largest S with that residue whose words still fit), run the machine cell by cell
to the next full event, and classify: 'ok' (in the layout), 'nolayout' (a full event outside the grammar), 'halt',
'none' (no full event within the step budget)."""
import sys, json, random, itertools
import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../../1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py'))
from wordchain import ptab, Sim, decode, parse_words, tape_left, tape_right, S_of, show, add_n, jump
def era_end(widths, r):
    """The last event of the era that starts from S = r (the chain law's own jump)."""
    w0=decode(r,widths)
    if w0 is None: return None
    j,w=jump(w0)
    if w is None: w=w0
    return S_of(w),w
def one(tr,n,nw,words,budget=3*10**6,maxev=200):
    s=Sim(tr,1<<18); s.load(tape_left(n,nw),tape_right(words)); stray=0
    for _ in range(maxev):
        e,k=s.run_to_event(budget); budget-=k
        if e=='HALT': return 'halt',stray
        if e is None: return 'none',stray
        w=parse_words(e[2])
        if w is not None: return ('ok' if stray==0 else 'ok_after_stray'),(stray,show(e[0],e[1],w))
        stray+=1
    return 'stray_limit',stray
if __name__=='__main__':
    M=sys.argv[1]; maxm=int(sys.argv[2]); maxw=int(sys.argv[3]); maxnw=int(sys.argv[4]); samples=int(sys.argv[5])
    tr=ptab(M); rnd=random.Random(int(sys.argv[6]) if len(sys.argv)>6 else 1); out={}
    cnt={}
    for _ in range(samples):
        m=rnd.randint(1,maxm)
        W=[rnd.randint(1,maxw)]+[rnd.randint(0,maxw) for _ in range(2*m)]
        w0=[[rnd.randint(0,1) for _ in range(k)] for k in W]
        j,w=jump(w0); w=w if w is not None else w0; r=None
        x=(S_of(w),w)
        if not x: continue
        S,w=x
        nw=rnd.randint(1,maxnw); n=rnd.randrange(3**nw)
        res,info=one(tr,n,nw,w)
        cnt[res]=cnt.get(res,0)+1
        print(json.dumps(dict(res=res,W=W,r=r,n=n,nw=nw,start=show(n,nw,w),next=info)),flush=True)
    print(json.dumps(dict(summary=cnt)),file=sys.stderr)
