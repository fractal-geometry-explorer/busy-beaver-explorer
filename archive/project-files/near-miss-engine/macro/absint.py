"""Token-level abstract closure for the macro system (macro.py rules + wall rules).
Side = top window of unit-runs + tail state (gram context). Units outward greedy: x='10', y='1', z='0'.
Run counts abstracted: exact 1..B, ('E') / ('O') big even / big odd (> B)."""
import sys, collections, itertools, pickle
sys.path.insert(0,'/tmp/w/mac')
import macro
from macro import Mac
B=int(sys.argv[1]) if len(sys.argv)>1 else 8
K=int(sys.argv[2]) if len(sys.argv)>2 else 6
G=int(sys.argv[3]) if len(sys.argv)>3 else 3
class NeedMore(Exception): pass
DEADPOP=[]
NEWG=[]
import os
NOSAT=os.environ.get('NOSAT','0')=='1'
CUR=[None]
class Stk(list):
    open=False
# patch macro.g / blank / pop to respect open stacks
def g(S,i):
    if i<len(S): return S[-1-i]
    if getattr(S,'open',False): raise NeedMore(S)
    return 0
def blank(S,i):
    if any(x==1 for x in S[:max(0,len(S)-i)]): return False
    if getattr(S,'open',False): raise NeedMore(S)
    return True
def pop(S,n):
    for _ in range(n):
        if S: S.pop()
        elif getattr(S,'open',False): raise NeedMore(S)
macro.g=g; macro.blank=blank; macro.pop=pop
def cls(c):
    if c<=B: return c
    return 'E' if c%2==0 else 'O'
def reps(k):
    if isinstance(k,int): return [k]
    base=B+1 if (B+1)%2==(0 if k=='E' else 1) else B+2
    return [base+2*i for i in range(REPS)]
REPS=int(sys.argv[4]) if len(sys.argv)>4 else 5
UNIT={'x':[1,0],'y':[1],'z':[0]}
def tokenize(cells):  # cells outward
    out=[];i=0;n=len(cells)
    while i<n:
        if cells[i]==1 and i+1<n and cells[i+1]==0: u='x'; i+=2
        elif cells[i]==1: u='y'; i+=1
        else: u='z'; i+=1
        if out and out[-1][0]==u: out[-1][1]+=1
        else: out.append([u,1])
    return out
def absruns(runs): return tuple((u,cls(c)) for u,c in runs)
def concretize(aruns,choice):
    cells=[]
    for (u,k),c in zip(aruns,choice): cells+=UNIT[u]*c
    return cells
# ---------- grams ----------
def learn(N,every):
    m=Mac(); Gs=set(); starts=set()
    for it in range(N):
        m.step()
        if m.mode[0]=='mac' and it%every==0:
            for side,S in (('L',m.L),('R',m.R)):
                r=absruns(tokenize(list(reversed(S))))+('$',)*(G-1)
                for i in range(len(r)-G+1): Gs.add((side,)+r[i:i+G])
    return Gs
# ---------- abstract configs ----------
# side abstraction: (window tuple of abstract runs, tail state tuple of G-1 items) ; tail ('$',..) means blank
def cadd(a,b):
    if isinstance(a,int) and isinstance(b,int): return [cls(a+b)]
    pa=(a%2) if isinstance(a,int) else (0 if a=='E' else 1)
    pb=(b%2) if isinstance(b,int) else (0 if b=='E' else 1)
    return ['E' if (pa+pb)%2==0 else 'O']
def csub1(a):
    if isinstance(a,int): return [a-1]
    # big class: values >B with parity; minus one
    res=['E' if a=='O' else 'O']
    if (B+1)%2==(1 if a=='O' else 0): res.append(B)
    return res
def canon(win,tail,side):
    """make the window/tail junction canonical; returns list of (win,tail)"""
    out=[]; work=[(list(win),tail)]
    while work:
        w,t=work.pop()
        if not w or t[0]=='$': out.append((tuple(w),t)); continue
        a=w[-1]; f=t[0]
        if a[0]==f[0] or (a[0]=='y' and f[0]=='z'):
            for run,nt in tail_pops(t,side):
                if a[0]==f[0]:
                    for c in cadd(a[1],f[1]): work.append((w[:-1]+[(a[0],c)],nt))
                else:
                    for c1 in csub1(a[1]):
                        for c2 in csub1(f[1]):
                            w2=w[:-1]+([('y',c1)] if c1!=0 else [])
                            if w2 and w2[-1][0]=='x':
                                for c in cadd(w2[-1][1],1): w3=w2[:-1]+[('x',c)]
                            else: w3=w2+[('x',1)]
                            if c2!=0: w3=w3+[('z',c2)]
                            work.append((w3,nt))
            continue
        out.append((tuple(w),t))
    return out
def side_from_cells(cells, tail, side):
    runs=absruns(tokenize(cells))
    win=runs[:K]; extra=runs[K:]
    # push extra runs (deepest last) into tail: build from deepest
    news=[]
    t=tail
    for r in reversed(extra):
        gram=(side,r)+t
        if gram not in GR: news.append(gram); GR.add(gram); GRIDX[gram[:-1]].append(gram)
        t=(r,)+t[:-1]
    return (win,t),news
def sides_from_cells(cells,tail,side):
    runs=absruns(tokenize(cells))
    res=[]
    for w,t in canon(runs,tail,side):
        # w may be longer than K: push extras
        win=w[:K]; extra=w[K:]; res_bad=[False]
        for r in reversed(extra):
            gram=(side,r)+t
            if gram not in GR:
                NEWG.append((gram,CUR[0]))
                if not NOSAT: GR.add(gram); GRIDX[gram[:-1]].append(gram)
                else: res_bad[0]=True
            t=(r,)+t[:-1]
        if not res_bad[0]: res.append((win,t))
    return res
def tail_pops(t,side):
    """possible (run, newtail) when popping the nearest tail run"""
    if t[0]=='$': return [('$',t)]
    res=[]
    for gram in GRIDX.get((side,)+t,()):
        res.append((t[0],t[1:]+(gram[-1],)))
    return res
def build_index():
    global GRIDX
    GRIDX=collections.defaultdict(list)
    for gram in GR: GRIDX[gram[:-1]].append(gram)
def succ(conf):
    """abstract successors of conf=(mode, Lside, Rside). returns list of confs, or raises Stuck info"""
    mode,(lw,lt),(rw,rt)=conf
    CUR[0]=conf
    out=set(); stuck=[]
    work=[(lw,lt,rw,rt)]
    while work:
        lw,lt,rw,rt=work.pop()
        lclosed = lt[0]=='$'; rclosed = rt[0]=='$'
        need=None
        results=[]
        for ri in range(REPS):
            lc=[reps(k)[ri] if not isinstance(k,int) else k for u,k in lw]
            for rj in range(REPS):
                rc=[reps(k)[rj] if not isinstance(k,int) else k for u,k in rw]
                Lc=concretize(lw,lc); Rc=concretize(rw,rc)
                m=Mac(); m.L=Stk(reversed(Lc)); m.R=Stk(reversed(Rc)); m.L.open=not lclosed; m.R.open=not rclosed; m.mode=('mac',mode)
                try:
                    r=m.find()
                    if r is None: stuck.append((mode,lw,lt,rw,rt)); continue
                    m.apply(r)
                except NeedMore as e:
                    need='L' if e.args[0] is m.L else 'R'; break
                results.append((m.mode[1],list(reversed(m.L)),list(reversed(m.R))))
            if need: break
        if need:
            if len(lw)+len(rw)>40:
                stuck.append(('deep',need,lw[:8],lt,rw[:8],rt)); continue
            if need=='L':
                for run,nt in tail_pops(lt,'L'):
                    if run=='$': work.append((lw,('$',)*(G-1),rw,rt))
                    else: work.append((lw+(run,),nt,rw,rt))
            else:
                for run,nt in tail_pops(rt,'R'):
                    if run=='$': work.append((lw,lt,rw,('$',)*(G-1)))
                    else: work.append((lw,lt,rw+(run,),nt))
            continue
        for md,Lc,Rc in results:
            if md=='raw': stuck.append(('raw',lw,lt,rw,rt)); continue
            for ls in sides_from_cells(Lc,lt,'L'):
                for rs in sides_from_cells(Rc,rt,'R'):
                    out.add((md,ls,rs))
    return out,stuck
def main():
    global GR
    GR=learn(int(sys.argv[5]) if len(sys.argv)>5 else 300000, 13)
    print('grams',len(GR),flush=True)
    # start: a real macro config
    m=Mac()
    while not (m.mode[0]=='mac'): m.step()
    for _ in range(50): m.step()
    while m.mode[0]!='mac': m.step()
    z=('$',)*(G-1)
    st=(m.mode[1], side_from_cells(list(reversed(m.L)),z,'L')[0], side_from_cells(list(reversed(m.R)),z,'R')[0])
    seen={st}; todo=collections.deque([st]); it=0; nst=0
    while todo:
        if it%2000==0: build_index()
        c=todo.popleft(); it+=1
        s,stk=succ(c)
        if stk:
            nst+=1
            if nst<=30: print("STUCK",stk[0],flush=True)
            continue
        for n in s:
            if n not in seen: seen.add(n); todo.append(n)
        if it%200==0: print(it,len(seen),len(GR),flush=True)
        if len(seen)>int(sys.argv[6]) if len(sys.argv)>6 else 200000: print('LIMIT'); break
    print('done',it,len(seen),'grams',len(GR),'stuck',nst)
if __name__=='__main__': main()
