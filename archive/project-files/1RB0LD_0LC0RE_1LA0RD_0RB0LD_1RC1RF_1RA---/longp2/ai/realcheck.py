import sys,os,collections
sys.path.insert(0,'/tmp/w/ai3'); sys.path.insert(0,'/tmp/w/ai')
import ai
from ai3 import *
os.chdir('/home/user/busy-beaver-explorer/holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---/py/transient')
sys.path.insert(0,'.')
exec(open('/tmp/w/cview.py').read().split("li=int(sys.argv[1])")[0])
KR={'d0':'t0','M':'t3','d1':'t11','X1':'t14','d2':'t17','X2':'t18','P':'t15'}
cache={}
def build(rows,left):
    # rows far end first
    key=None; B=None
    first=rows[0]
    if left=='10':
        # '10' over blank as a Q0 row: try t2 (digit 1) and t5 (x3); start object from row on blank
        pass
    B=end_aware(ROWS[first][2],0); key=('END',ROWS[first][2])
    for r in rows:
        ck=(r,key)
        if ck not in cache:
            k2,C=norm(compose(r,B)); cache[ck]=(k2,C)
        key,B=cache[ck]
    return B
def accepts(B,trans):
    cur={B.start}
    for i,(c,a) in enumerate(trans):
        nxt=set()
        for s in cur:
            for aa,ns in B.g.get(s,{}).get(c,()):
                if aa==a and ns is not None: nxt.add(ns)
                if aa==a and ns is None: return ('terminal',i,a)
        if not nxt: return ('reject',i,(c,a),[ {cc:sorted(o,key=str) for cc,o in B.g[s].items()} for s in list(cur)[:2]])
        cur=nxt
    return ('ok',len(trans))
RW=[(r,e,ty,nx) for r,(encs,ty,nx) in ROWS.items() for e in encs]
def tparse(cells,maxp=6):
    n=len(cells)
    # ok[j] = set of protocols p such that cells[0:j] is a chain whose front row answers p
    ok=[dict() for _ in range(n+1)]
    ok[0]={q:None for q in range(4)}
    for j in range(1,n+1):
        for r,e,ty,nx in RW:
            L=len(e)
            if L<=j and cells[j-L:j]==e and nx in ok[j-L] and ty not in ok[j]: ok[j][ty]=(r,j-L,nx)
    out=[]
    for q in (0,3,1,2):
        if q in ok[n]:
            rows=[]; j=n; qq=q
            while j>0:
                r,j2,nx=ok[j][qq]; rows.append(r); j=j2; qq=nx
            out.append(rows[::-1])
    return out
res=collections.Counter()
for li in range(int(sys.argv[1]),int(sys.argv[2])):
    cand=find_start(li)
    if cand is None: res['nostart']+=1; continue
    tape,p,s,lo,hi=load(li); p,s=run(tape,p,s,cand[0]); B0=p
    r,toks=wf_tokens(tape,lo,p-2,0)
    e=p-2
    for tk in toks: e-=len(tk.split(':')[1])
    left=''.join(str(tape.get(i,0)) for i in range(lo,e+1))
    cells=''.join(str(tape.get(i,0)) for i in range(lo,p-1))   # far end .. engine boundary
    parses=tparse(cells)
    if not parses: res['noparse']+=1; continue
    b=p-2; trans=[]; pend=None; t=0; ov=None; extra=None
    while t<3000000:
        c=tape.get(p,0); tr=T[(s,c)]
        if tr is None: break
        if tr[0]: tape[p]=1
        else: tape.pop(p,None)
        np_=p+tr[1]; ns=tr[2]; t+=1
        if p==b+1 and np_==b: pend=ns
        elif p==b and np_==b+1: trans.append((pend,ns))
        if np_<lo and ov is None: ov=t
        p=np_; s=ns
        if ov is not None and p==B0 and extra is None: extra=t+20000
        if extra is not None and t>extra: break
    out=None
    for rows in parses:
        o=accepts(build(rows,''),trans)
        if o[0]=='ok': out=o; break
        if out is None: out=o
    res[out[0]]+=1
    if out[0]!='ok' and res[out[0]]<=5: print(li,out,len(trans),trans[:12])
print(res, 'cache',len(cache))
