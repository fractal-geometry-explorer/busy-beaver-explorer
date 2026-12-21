"""Parse Coq-printed PR 93 FastStates (src orientation) into a truncated explicit config."""
import re,sys,json
CAP=int(sys.argv[3]) if len(sys.argv)>3 else 200_000_000
def D(n): return [1]+[1,1]*n+[0,0]
def Sw(n): return [1]+[0,1]*(1+n)
def PL(n): return [1,0]*(n+4)+[1,1]*n+Sw(0)+Sw(0)
def DEF(a,k): return [1,0]*a+[1]*k+[0,1]+Sw(0)
def tok(s):
    s=s.replace('BB62.S0','0').replace('BB62.S1','1').replace('%N','').replace('BB62.','').replace('TM.','')
    return re.findall(r'SW_raw|SW_DEF|SW_DF|SW_DB|SW_D|SW_S|SW_PL|Some|None|RAW|MR|ML|MJ|r_raw|d_front|d_back|r_tail|nil|\d+|[A-F]\b|L\b|R\b|\(|\)|::|"J\d+"',s)
class P:
    def __init__(s,t): s.t=t; s.i=0
    def pk(s): return s.t[s.i]
    def nx(s): s.i+=1; return s.t[s.i-1]
def parse_list(p,item):
    out=[]
    while True:
        if p.pk()=='nil': p.nx(); return out
        out.append(item(p)); assert p.nx()=='::'
def sym(p): return int(p.nx())
def digit(p):
    assert p.nx()=='('; a=int(p.nx()); b=int(p.nx()); assert p.nx()==')'; return (a,b)
def word(p):
    k=p.nx()
    par=p.pk()=='('
    if k=='SW_raw':
        if par: p.nx()
        w=parse_list(p,sym)
        if par: assert p.nx()==')'
        return ('raw',w)
    if k=='SW_DEF': return ('DEF',DEF(int(p.nx()),int(p.nx())))
    if k in('SW_DF','SW_DB'):
        if par: p.nx()
        ds=parse_list(p,digit)
        if par: assert p.nx()==')'
        return (k,ds)
    n=int(p.nx()); return ('w',{'SW_D':D,'SW_S':Sw,'SW_PL':PL}[k](n))
def run(p):
    assert p.nx()=='('; w=word(p); n=int(p.nx()); assert p.nx()==')'; return (w,n)
def expand_word(w):
    k,v=w
    if k in('raw','DEF','w'): return [('w',v,1)]
    ds=[(D(n),c) for n,c in v]
    if k=='SW_DB': ds=ds[::-1]
    return [('w',x,c) for x,c in ds]
class Side:
    def __init__(s,cap): s.cells=[]; s.cap=cap; s.trunc=False
    def add(s,w,n):
        if s.trunc: return
        room=s.cap-len(s.cells)
        if len(w)*n>room:
            s.cells+= (w*(room//len(w)+1))[:room]; s.trunc=True
        else: s.cells+=w*n
def parse_state(p):
    assert p.nx()=='('
    L=parse_list(p,run); f={}
    for key in ('r_raw','d_front','d_back','r_tail'):
        while p.pk()!=key: p.nx()
        p.nx(); f[key]=parse_list(p,run if key in('r_raw','r_tail') else digit)
    while p.pk() not in ('RAW','MR','ML','MJ'): p.nx()
    m=p.nx(); mode=(m,) if m!='RAW' else ('RAW',p.nx(),p.nx())
    left=Side(CAP); right=Side(CAP)
    for w,n in L:
        for _,x,c in expand_word(w):
            # left runs are nearest-first; words listed in reading order leftwards? (as in PR 82: words nearest-first, cells nearest-first)
            left.add(x,c*n) if c==1 else [left.add(x,c) for _ in range(n)]
    for w,n in f['r_raw']:
        for _,x,c in expand_word(w): right.add(x,c*n) if c==1 else [right.add(x,c) for _ in range(n)]
    for n,k in f['d_front']: right.add(D(n),k)
    for n,k in reversed(f['d_back']): right.add(D(n),k)
    for w,n in f['r_tail']:
        for _,x,c in expand_word(w): right.add(x,c*n) if c==1 else [right.add(x,c) for _ in range(n)]
    return left,right,mode,L,f
def config(left,right,mode):
    m=mode[0]; r=right.cells; l=left.cells
    if m=='MR': q='A'; r=[0,1,0,0]+r; hr=True
    elif m=='ML': q='B'; r=[1]+r; hr=False
    elif m=='MJ': q='C'; r=[1,0,0]+r; hr=False
    else: q=mode[1]; hr=(mode[2]=='R')
    cells=list(reversed(l))+r
    head=len(l) if hr else len(l)-1
    return q,cells,head
if __name__=='__main__':
    txt=open(sys.argv[1]).read(); want=sys.argv[2]
    for b in re.split(r'(?=\("J\d+")',txt):
        mm=re.match(r'\("J(\d+)"',b)
        if not mm or mm.group(1)!=want: continue
        p=P(tok(b))
        while p.pk()!='Some': p.nx()
        p.nx()
        l,r,mode,L,f=parse_state(p)
        q,cells,h=config(l,r,mode)
        sys.stderr.write(f'J{want} mode {mode} state {q} cells {len(cells)} head {h} ltrunc {l.trunc} rtrunc {r.trunc}\n')
        sys.stdout.write(f'{q} {h} {int(l.trunc)} {int(r.trunc)}\n'+''.join(map(str,cells))+'\n')
