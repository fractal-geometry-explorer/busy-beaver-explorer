"""Abstract closure check at E-stops (E on a 0 with a 1 to its right).
State: L = ('x', word) exact (blank to its left) or ('c', window) (unknown older cells then window);
R = (blocks, tail): blocks ('e', n) exact or ('p', parity) meaning >= BIG with that parity; tail 'B' blank or
'R' one or more blocks >= 3 then blank."""
import sys, itertools, collections
sys.path.insert(0,'/home/user/bbe/tools/py')
from bbtools.symtm import Config, run, Machine, NeedSplit, TouchContext, Halted, Rep, Ctx, Blank, Lin
from sx import MS, estop

m=sys.argv[1]; W=int(sys.argv[2]); BIG=int(sys.argv[3]); KEEP=int(sys.argv[4])
M=Machine.parse(MS[m])
K=6
ALLOWED=set(['001010', '010010', '010100', '010101', '010110', '011010', '100101', '101001', '101010', '101011', '101101', '110101'])
if len(sys.argv)>5 and sys.argv[5]!='none': ALLOWED=set(open(sys.argv[5]).read().split())
PREFIX='101010'
def ok_factors(w):
    s=''.join(map(str,w))
    if len(s)<K: return any(s in a for a in ALLOWED)
    return all(s[i:i+K] in ALLOWED for i in range(len(s)-K+1))
PREF=set(['1','10','101','1010','10101','101010'])
def ok_exact(w):
    s=''.join(map(str,w))
    return ok_factors(w) and s[:6] in PREF
V=W//2+2   # small/big threshold for variables

def block_tok(b,i):
    if b[0]=='e': return [1]*b[1], None
    par=b[1]; r=BIG-2 + ((BIG-2-par)%2)   # 2 + 2x + r >= BIG, parity of r == par
    return [1,1,Rep((1,1),Lin(f'x{i}'))]+[1]*r, f'x{i}'

def build(mode,Ls,Rs):
    kind,w=Ls
    left=([Blank()] if kind=='x' else [Ctx('L')])+list(w)
    blocks,tail=Rs
    right=[0] if mode=='E' else []; vs=[]
    for i,b in enumerate(blocks):
        tk,v=block_tok(b,i); right+=tk
        if v: vs.append(v)
        if i<len(blocks)-1 or tail=='R': right.append(0)
    right.append(Ctx('R') if tail=='R' else Blank())
    return Config(left,4 if mode=='E' else 2,right), vs

class Bad(Exception): pass

def cstop(c):
    if c.steps.is_zero() or c.state!=2: return False
    l=c.left[-4:]
    if not (len(l)==4 and all(isinstance(x,int) for x in l) and l==[0,0,1,0]): return False
    from bbtools.symtm import _unroll_front
    try:
        cc=c.copy(); a=_unroll_front(cc.right)
        if a==1: return True
        cc.right.pop(0); b=_unroll_front(cc.right)
        return b==1
    except Exception: return False
def stop(c): return estop(c) or cstop(c)

def abstract_block(e, idx):
    """e: Lin with free vars >=0 -> list of abstract blocks"""
    c=e.k; coeffs=list(e.c.values())
    if not coeffs:
        if c>=BIG: return [('p',c%2)]
        return [('e',c)]
    pars=[c%2] if all(a%2==0 for a in coeffs) else [0,1]
    out=[]
    for v in range(c,BIG):
        if v%2 in pars or not all(a%2==0 for a in coeffs):
            # reachable exact value? with gcd considerations ignore: overapprox
            out.append(('e',v))
    for p in pars: out.append(('p',p))
    return out

def results(f, vs):
    """abstract the symbolic end config f; yields (Ls,Rs)"""
    allv=sorted(set(vs))
    for choice in itertools.product(*[list(range(V))+['big'] for _ in allv]):
        env={}; 
        for v,ch in zip(allv,choice):
            env[v]= Lin(ch) if ch!='big' else Lin(V)+Lin(v+'_')
        def sub(t):
            if isinstance(t,Rep):
                n=Lin(t.n.k); 
                for vv,a in t.n.c.items(): n=n+a*env[vv]
                return Rep(t.word,n)
            return t
        left=[sub(t) for t in f.left]; right=[sub(t) for t in f.right]
        # L window: last W cells
        cells=[]; complete=True
        for t in reversed(left[1:]):
            if isinstance(t,int): cells.append(t)
            elif isinstance(t,Rep):
                if t.n.is_const(): cells.extend(list(reversed(t.word))*t.n.k)
                else:
                    cells.extend(list(reversed(t.word))*t.n.k); complete=False; break
            else: raise Bad(('Ltok',t))
            if len(cells)>=W: complete=False; break
        cells=list(reversed(cells))
        if complete and isinstance(left[0],Blank):
            while cells and cells[0]==0: cells.pop(0)
            if len(cells)<=W:
                Ls=('x',tuple(cells))
                if not ok_exact(cells): raise Bad(('L exact leaves class',''.join(map(str,cells))))
            else: Ls=('c',tuple(cells[-W:]))
        else:
            Ls=('c',tuple(cells[-W:]))
        if not ok_factors(Ls[1]): raise Bad(('L leaves class',''.join(map(str,Ls[1]))))
        # R blocks
        mode='E' if f.state==4 else 'C'
        if mode=='E':
            assert right[0]==0, right
            toks=right[1:-1]
        else: toks=right[:-1]
        tail=right[-1]
        blocks=[]; cur=Lin(0); 
        for t in toks:
            if t==0: blocks.append(cur); cur=Lin(0)
            elif t==1: cur=cur+1
            elif isinstance(t,Rep) and set(t.word)=={1}: cur=cur+len(t.word)*t.n
            else: raise Bad(('Rtok',t))
        if isinstance(tail,Blank):
            if not (cur.is_zero()): blocks.append(cur)
            # strip trailing zero-blocks (trailing zeros)
            while blocks and blocks[-1].is_zero(): blocks.pop()
            tl='B'
        else:
            tl='R'   # cur merges into first rest block
        for i,b in enumerate(blocks):
            if b.is_const() and b.k==0 and not (i==0 and mode=='C'): raise Bad(('zero block in R',))
            if i>=1 and b.k<3: raise Bad(('small block',i,b))
        if not blocks and mode=='E': raise Bad(('empty R',))
        absl=[abstract_block(b,i) for i,b in enumerate(blocks)]
        # fold
        if len(absl)>KEEP:
            absl=absl[:KEEP]; tl='R'
        for combo in itertools.product(*absl):
            yield mode,Ls,(tuple(combo),tl)

def transitions(mode,Ls,Rs,depth=0):
    if depth>40: raise Bad(('depth',Ls,Rs))
    cfg,vs=build(mode,Ls,Rs)
    try:
        f=run(M,cfg.copy(),stop,max_moves=20000,rotate=True)
    except TouchContext as e:
        name=str(e)
        if name=='L':
            w=Ls[1]; out=[]
            for c in (0,1):
                nw=(c,)+w
                if ok_factors(nw): out+=transitions(mode,('c',nw),Rs,depth+1)
            if ok_exact(w): out+=transitions(mode,('x',w),Rs,depth+1)
            return out
        if name=='R':
            blocks,tail=Rs; out=[]
            opts=[('e',v) for v in range(3,BIG)]+[('p',0),('p',1)]
            for b in opts:
                for t in ('R','B'):
                    out+=transitions(mode,Ls,(blocks+(b,),t),depth+1)
            return out
        raise Bad(('touch',name,Ls,Rs))
    except Halted as e:
        raise Bad(('HALT',Ls,Rs,str(e)))
    except NeedSplit as e:
        raise Bad(('split',str(e),Ls,Rs))
    except RuntimeError as e:
        raise Bad(('long',Ls,Rs))
    try:
        return list(results(f,vs))
    except Bad as e:
        raise Bad(e.args[0]+(('from',mode,Ls,Rs,repr(cfg),repr(f)),))

if __name__=='__main__':
    # initial: exact empty L at left end with generic R
    from amacro import macro_step
    from runmacro_lib import first_estop
    import amacro
    n,L,R=first_estop(m)
    init=set()
    while n<float(sys.argv[6] if len(sys.argv)>6 else 1e6):
        L,R,st,key=macro_step(M,L,R); n+=st
        if n>2e4:
            Ls=('x',tuple(L)) if len(L)<=W else ('c',tuple(L[-W:]))
            bl=tuple(('e',b) if b<BIG else ('p',b%2) for b in R[:KEEP])
            init.add(('E',Ls,(bl,'R' if len(R)>KEEP else 'B')))
    init=list(init); print('init states',len(init))
    while True:
      seen=set(init); todo=list(init); n=0; restart=False
      while todo:
          s=todo.pop(); n+=1
          try: nxt=transitions(*s)
          except Bad as e:
              a=e.args[0]
              if a[0] in ('L leaves class','L exact leaves class'):
                  w=a[1]
                  if a[0]=='L exact leaves class' and w[:6] not in PREF:
                      PREF.add(w[:6]); print('learn prefix',w[:6],flush=True)
                  for i in range(len(w)-K+1):
                      if w[i:i+K] not in ALLOWED: ALLOWED.add(w[i:i+K]); print('learn',w[i:i+K],a,flush=True)
                  if len(w)<K and not any(w in x for x in ALLOWED): print('short window',w,a); sys.exit(1)
                  restart=True; break
              print('BAD',a); sys.exit(1)
          for t in nxt:
              if t not in seen: seen.add(t); todo.append(t)
          if n%2000==0: print(n,len(seen),len(todo),flush=True)
      if restart: continue
      print('CLOSED',len(seen)); print(sorted(ALLOWED)); print(sorted(PREF)); break
