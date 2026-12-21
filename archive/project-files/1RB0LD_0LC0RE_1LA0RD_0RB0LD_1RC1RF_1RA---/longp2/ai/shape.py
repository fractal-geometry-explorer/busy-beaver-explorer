import sys,time,collections; sys.path.insert(0,'/tmp/w/ai3'); sys.path.insert(0,'/tmp/w/ai')
import ai
from ai3 import *
D=0; MAXL=int(sys.argv[1])
RW=[(tw(e),PN[ty],PN[nx],r) for r,(encs,ty,nx) in ROWS.items() for e in encs]
def parses(w,q,behind):
    """w (left->right) = rows, front row answering q, last row's nx in behind"""
    # right to left
    def go(j,q):
        if j==0: return q in behind
        for e,ty,nx,r in RW:
            L=len(e)
            if ty==q and L<=j and w[j-L:j]==e and go(j-L,nx): return True
        return False
    return go(len(w),q)
def bprot(B,bs):
    if isinstance(bs,tuple) and bs and bs[0]=='QS': return set(q for q,ph in bs[1] if ph==0)
    return None
objs={}; frontier=[]; stat=collections.Counter(); bad={}
def add(O,p,desc,B):
    key,C=norm(O)
    R=ai.LASTR
    for s,mem in R.items():
        if not (isinstance(s,tuple) and len(s)==3 and s[2][0]=='post'): continue
        qs=set(q for q,ph in mem if ph==0)
        if not qs: continue
        # behind state protocol
        bnode=s[1]
        bq=None
        g=B.g.get(bnode)
        # canonical objects: QS states were renumbered; recover protocols by simulation check on B
        bq=BPROT.get(id(B),{}).get(bnode)
        if bq is None: stat['behind?']+=1; continue
        if len(qs)>1 or len(bq)>1: stat['multi']+=1; continue
        ok=any(parses(s[0],q,bq) for q in qs)
        stat['ok' if ok else 'bad']+=1
        if not ok: bad.setdefault((s[0],tuple(sorted(qs)),tuple(sorted(bq))),desc)
    k=(key,p)
    if k in objs: return
    objs[k]=(C,p,desc); frontier.append(k)
BPROT={}
def protmap(C):
    """protocols (phase 0) each state of canonical object C is simulated by"""
    ai.collapse(C); R=ai.LASTR
    return {s:set(q for q,ph in R[s] if ph==0) for s in R}
for r,(encs,ty,nx) in ROWS.items():
    E=end_aware(nx,D); BPROT[id(E)]={}
    add(compose(r,E),ty,(r,'END'),E)
lvl=0
while frontier and lvl<MAXL:
    lvl+=1; cur=frontier; frontier=[]
    for k in cur:
        B,p,desc=objs[k]
        if id(B) not in BPROT: BPROT[id(B)]=protmap(B)
        for r,(encs,ty,nx) in ROWS.items():
            if nx==p: add(compose(r,B),ty,(r,desc),B)
    print('level',lvl,len(objs),dict(stat),flush=True)
for k,v in list(bad.items())[:30]: print(k,v)
print(len(bad))
