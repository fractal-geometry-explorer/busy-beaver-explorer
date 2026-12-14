"""Catalogue of the end moves of overflow excursions of 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA.

Runs the macro model (group_macro.py) and records, for every end move made while the old tape is not a normal end
(01)^j, the shortest stretch of tape it reads (left suffix, right prefix).  `families` generalises each run of
converted blocks 010010 in the right prefix into a repeat (010010)^k and keeps the generalisation when the symbolic
run (bbtools.symtm) still ends at a carry start.  The family list is py/excursion_families.txt, proved in
lean/ExcursionRaw.lean (py/excursion_lean.py) and restated in lean/ExcursionFam.lean (py/excursion_fam_lean.py).

usage: python3 excursion_moves.py real F874.TXT K OUT.json   (from a tmrun B-right line, until the excursion ends)
       python3 excursion_moves.py syn SEED N K OUT.json      (N random overflow tapes, K passes each)
       python3 excursion_moves.py families OUT1.json ...     (print the families with counts)
"""
# collect move instances (kind, state, left-suffix cells, right-prefix cells incl '_' for blank) from macro runs
import os, sys, re, random, collections, json
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import group_macro as G
from group_pass import cells_of
from bbtools.symtm import Config, Ctx, Blank, Rep, run as srun, TouchContext, NeedSplit, Halted
inst=collections.Counter()
def ycells(Y):
    out=[]
    for x in Y:
        if isinstance(x,int): out.append(x)
        elif isinstance(x,Rep): out+= [int(c) for c in x.word]*int(x.n.k)
        elif isinstance(x,Blank): out.append('_'); break
    return out
def minimal(reading,state,Yc):
    for m in range(1,len(Yc)+1):
        if Yc[m-1]=='_': right=Yc[:m-1]+[Blank()]
        else: right=list(Yc[:m])+[Ctx('R')]
        for j in [2,4,6,8,12,16,24,32,48,64,96]:
            if j>len(reading): break
            c=Config([Ctx('L')]+reading[-j:],state,list(right))
            try: srun(G.m,c,lambda c: G.cs_stop(c,None),max_moves=200000,rotate=True)
            except TouchContext as e:
                if str(e)=='R': break
                continue
            except NeedSplit: break
            return j,m
        if Yc[m-1]=='_': break
    return None
def rec(kind,reading,state,Y):
    Yc=ycells(Y)[:600]
    r=minimal(reading,state,Yc)
    if r is None: inst[(kind,state,'?','?')]+=1; return
    j,m=r
    inst[(kind,state,''.join(map(str,reading[-j:])),''.join(map(str,Yc[:m])))]+=1
def drive(gs,Y,MAXP,stopnormal=False):
    nov=0
    for k in range(MAXP):
        r=G.core(gs)
        if r[0]=='ok':
            if not G.is_normal(Y): rec('RA',G.gcells(list(reversed(r[1][:8])))+[0,1,0],2,Y)
            gs,Y,st=G.end_transition(r[1],Y)
        elif r[0]=='overflow':
            _,pre,g=r; nov+=1; inst[('OV',G.is_normal(Y),'%d.%d'%g,'')]+=1; gs,Y,st=G.overflow(pre,g,Y)
        elif r[0]=='Eend':
            _,P,rr=r; reading=G.gcells(list(reversed(rr[:2])))+[0,1]*P+[1,1,1]
            if not G.is_normal(Y): rec('EE',G.gcells(list(reversed(rr[:8])))+[0,1]*P+[1,1,1],4,Y)
            ng,Y,st=G.local(reading,4,Y,ctxleft=len(rr)>2); gs=ng+rr[2:]
        else: inst[('STUCK',)]+=1; return
        if stopnormal and nov and G.is_normal(Y) and k>20: return

from bbtools.symtm import STATES
def stop(c):
    if c.state!=1 or c.steps.is_zero(): return False
    r=c.right
    l=c.left
    return len(r)>=3 and r[:3]==[0,0,1] and len(l)>=3 and l[-1]==1 and l[-2]==1
def tryrun(s):
    c=Config.parse(s)
    try: srun(G.m,c,stop,max_moves=200000,rotate=True)
    except (TouchContext,NeedSplit,Halted,RuntimeError) as e: return None
    return c
def family(state,l,r):
    st=STATES[state]
    blank = r.endswith('_')
    body = r[:-1] if blank else r
    tail = '0^inf' if blank else 'R'
    cands=[]
    for mm in re.finditer(r'(?=((?:010010)+))', body):
        i=mm.start(); run=mm.group(1)
        cands.append((len(run),i,run))
    cands.sort(reverse=True)
    tried=set()
    for n,i,run in cands:
        if (i,n) in tried: continue
        tried.add((i,n))
        pre,post=body[:i],body[i+n:]
        for lit in range(0, n//6+1):
            s=f"L {l} {st}> {pre} {'010010'*lit} (010010)^k {post} {tail}".replace('  ',' ')
            s=re.sub(' +',' ',s)
            c=tryrun(s)
            if c is not None: return s,c
    s=re.sub(' +',' ',f"L {l} {st}> {body} {tail}")
    c=tryrun(s)
    return (s,c) if c is not None else (s,None)

if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='families':
    
        inst=collections.Counter()
        for f in sys.argv[2:]:
            for k,n in json.load(open(f)): inst[tuple(k)]+=n
        fams=collections.Counter(); ex={}; other=collections.Counter()
        for k,n in inst.items():
            if k[0] not in ('RA','EE'): other[k]+=n; continue
            if k[2]=='?': other[k]+=n; continue
            s,c=family(k[1],k[2],k[3])
            fams[s]+=n; ex[s]=str(c)
        for s,n in sorted(fams.items(),key=lambda x:-x[1]): print(n,'|',s,'==>',ex[s])
        print(len(fams),'families'); print(dict(other))
    
        sys.exit(0)

    if mode=='real':
        e,gs=G.frame_from_tmrun_line(cells_of(open(sys.argv[2]).readline())); gs,Y=G.cs_from_bright(e,gs)
        drive(gs,Y,int(sys.argv[3]),True)
    else:
        OVF=[[(1,4),(2,5),(2,3),(4,3)],[(1,4),(2,6),(4,3)],[(1,4),(2,6),(3,5),(3,6)],[(1,4),(2,5),(2,3),(3,5),(3,3)]]
        rnd=random.Random(int(sys.argv[2])); N=int(sys.argv[3]); MAXP=int(sys.argv[4])
        DP=[(2,2),(2,3),(2,5),(3,5),(4,3)]
        for t in range(N):
            far=list(rnd.choice(OVF)); w=rnd.randint(0,3)
            for i in range(rnd.randint(2,12)):
                far.append(rnd.choice(DP)); far+=[(2,2)]*w; w=max(0,w*2+rnd.randint(-3,2))
            try: drive(list(reversed(far)),[Blank()],MAXP)
            except Halted: inst[('HALT',)]+=1
    json.dump([[list(k),n] for k,n in inst.items()],open(sys.argv[-1],'w'))
    print(len(inst),'instances', sum(1 for k in inst if k[0] in ('RA','EE')),'move kinds',file=sys.stderr)
