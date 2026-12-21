"""Window closure for the hole-wandering trio (group G13): an abstract closure check at E-stops (E on a 0 with a 1
to its right) and C-stops (a sub-round's sweep starting).  First written on 9 December (g13-blocks/scratch/absbfs.py).

State: L = ('x', word) exact (blank to its left) or ('c', window) (unknown older cells, then window);
R = (blocks, tail): blocks ('e', n) exact or ('p', parity) meaning >= BIG with that parity; tail 'B' blank or
'R' one or more blocks >= 3 then blank.  The cells left of the window are assumed to have all their KF-cell factors
in the language ALLOWED, which is learned (and the search restarted) until it is closed.

18 December fixes (soundness): every cell of the new left part is now checked against the language, not only the
last W kept in the window (the 9 December version dropped cells unchecked and later re-guessed them from the
language); and a window is widened whenever a cell within 5 of the context changes.  Machine B uses its own stop
points (not right after 0 0).

Optional assumptions, each dropping the E-stops that break it (counted in 'pruned'):
  MINRUNANY=k  when the left part ends in 0 (a sub-round opens next) and the window shows the cell below its last
               pair run, that run has at least k pairs;
  MINRUN=k     the same only for a run sitting on a mark 00;   MINOPEN=k  the first block at an opening is >= k.
Results (18 December, W = 10, BIG = 8, KEEP = 2, start from the real stop points to 10^6 steps):
  A (..._0RA0LA): no assumption: reaches 111 (halting shape).  MINRUNANY=2: CLOSED, 1,075 states.
  C (..._---1LB): MINRUNANY=2: CLOSED, 1,031 states.
  B (..._1RA0RE): does not close (language grows to 111...1).
With 8-cell factors (KF=8, W = 12, starting language words/A8.txt or words/C8.txt, the 8-cell factors seen at
stop points to 3e9 steps): with MINRUNANY=2 A closes (2,410 states) and C closes (2,366).  With no assumption A and C both fail:
a pop empties the window, the guessed cells below it are any substring of the language, and the closure learns
windows such as 110010 and then 0111, drifting to (0011)^n.  The factor language cannot say how much of a run is
left under the hole, which is what the opening lemma needs.
Untrusted Python over bbtools.symtm runs; not a proof.

usage (from the repo root): MINRUNANY=2 python3 tools/py/g13/winclosure.py A 10 8 2 none 1e6
"""
import sys, itertools, collections
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bbtools.symtm import Config, run, Machine, NeedSplit, TouchContext, Halted, Rep, Ctx, Blank, Lin
import g13stops
from g13stops import MS, estop

m=sys.argv[1]; W=int(sys.argv[2]); BIG=int(sys.argv[3]); KEEP=int(sys.argv[4])
M=Machine.parse(MS[m])
if m=='B': g13stops.EXCL=True   # its stop points exclude E right after 0 0 (tools/py/g13/macro.py)
K=int(os.environ.get('KF','6'))
ALLOWED=set(['001010', '010010', '010100', '010101', '010110', '011010', '100101', '101001', '101010', '101011', '101101', '110101'])
if len(sys.argv)>5 and sys.argv[5]!='none': ALLOWED=set(open(sys.argv[5]).read().split())
PREFIX='101010'
SUBS={a[i:j] for a in ALLOWED for i in range(len(a)+1) for j in range(i,len(a)+1)}
def ok_factors(w):
    s=''.join(map(str,w))
    # a window shorter than a factor is the end of a longer left part, so it must be in SUBS: the substrings of the
    # factors, plus short windows learned like factors (the closure then proves them reachable-closed)
    if len(s)<K: return s in SUBS
    return all(s[i:i+K] in ALLOWED for i in range(len(s)-K+1))
PREF=set(['1','10','101','1010','10101','101010'])
def ok_exact(w):
    s=''.join(map(str,w))
    # an exact left part is known completely: a short one has no K-cell factor to check
    return (len(s) < K or ok_factors(w)) and s[:6] in PREF
V=W//2+2
import os
MINOPEN=int(os.environ.get('MINOPEN','0'))
MINRUN=int(os.environ.get('MINRUN','0'))
MINRUNANY=int(os.environ.get('MINRUNANY','0'))
import re as _re
PRUNED=collections.Counter(); PRUNEX={}; CUR=[None]   # small/big threshold for variables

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
class NeedLonger(Exception): pass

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

def full_left_check(f, Ls):
    """18 December: every cell of the new left part, not only the last W kept in the window, must have its 6-cell
    factors in the language (Reps with a variable count are checked at counts 0 to 5 and V to V + 3), and the first
    5 cells after the context must be the old window's (so no factor across the context boundary changed)."""
    toks = f.left[1:]
    samples = sorted(set(list(range(0, 6)) + [V, V + 1, V + 2, V + 3]))
    names = sorted({v for t in toks if isinstance(t, Rep) for v in t.n.c})
    combos = itertools.product(samples, repeat=len(names)) if len(names) <= 3 else [tuple([s] * len(names)) for s in samples]
    for combo in combos:
        env = dict(zip(names, combo)); cells = []
        for t in toks:
            if isinstance(t, int): cells.append(t)
            elif isinstance(t, Rep):
                n = t.n.subs(env)
                if n < 0: raise Bad(('negative count', repr(t)))
                cells.extend(list(t.word) * n)
            else: raise Bad(('Ltok', t))
        if isinstance(f.left[0], Blank):
            while cells and cells[0] == 0: cells.pop(0)
            if not ok_exact(cells): raise Bad(('L exact leaves class', ''.join(map(str, cells))))
        elif not ok_factors(cells):
            if os.environ.get('DBG'): print('DBG', Ls, env, repr(f.left)[:300], flush=True)
            raise Bad(('L leaves class', ''.join(map(str, cells))))
        if Ls[0] == 'c':
            w = list(Ls[1]); m = min(K - 1, len(cells))
            if len(w) < m or cells[:m] != w[:m]:
                # a cell within 5 of the context changed, or the window is too short to tell: widen the window
                if len(w) >= 40: raise Bad(('junction', ''.join(map(str, w)), ''.join(map(str, cells[:12]))))
                raise NeedLonger()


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
            if mode=='E' and Ls[1] and Ls[1][-1]==0 and MINRUN:
                mm=_re.search(r'00((?:10)*)$', ''.join(map(str,Ls[1])))
                if mm and len(mm.group(1))//2 < MINRUN: PRUNED['run%d'%(len(mm.group(1))//2)]+=1; continue
            if mode=='E' and Ls[1] and Ls[1][-1]==0 and combo and combo[0][0]=='e' and combo[0][1]<MINOPEN: PRUNED[combo[0][1]]+=1; PRUNEX.setdefault((''.join(map(str,Ls[1])),combo), CUR[0]); continue
            yield mode,Ls,(tuple(combo),tl)

def pruned_state(mode, Ls, Rs):
    """The assumptions MINRUN / MINOPEN, applied to a state (also to windows widened during a transition)."""
    if mode != 'E' or not Ls[1] or Ls[1][-1] != 0: return False
    if MINRUN:
        mm = _re.search(r'00((?:10)*)$', ''.join(map(str, Ls[1])))
        if mm and len(mm.group(1)) // 2 < MINRUN:
            PRUNED['run%d' % (len(mm.group(1)) // 2)] += 1; return True
    if MINRUNANY:
        w = ''.join(map(str, Ls[1])); mm = _re.search(r'((?:10)*)$', w)
        if len(mm.group(1)) < len(w) and len(mm.group(1)) // 2 < MINRUNANY:
            PRUNED['any%d' % (len(mm.group(1)) // 2)] += 1; return True
    b = Rs[0][0] if Rs[0] else None
    if MINOPEN and b and b[0] == 'e' and b[1] < MINOPEN:
        PRUNED[b[1]] += 1; return True
    return False


def transitions(mode,Ls,Rs,depth=0):
    if pruned_state(mode, Ls, Rs): return []
    if depth==0: CUR[0]=(mode,''.join(map(str,Ls[1])),Ls[0],Rs)
    if depth>40: raise Bad(('depth',Ls,Rs))
    cfg,vs=build(mode,Ls,Rs)
    try:
        f=run(M,cfg.copy(),stop,max_moves=20000,rotate=True)
        full_left_check(f, Ls)
    except (TouchContext, NeedLonger) as e:
        name='L' if isinstance(e, NeedLonger) else str(e)
        if name=='L' and Ls[0]=='x': raise Bad(('NeedLonger on exact', Ls))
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
    from bbtools.stopmacro import StopMacro
    SM=StopMacro(MS[m], exclude00=MS[m].endswith('1RA0RE'))
    n,L,R=SM.first_stop()
    init=set()
    while n<float(sys.argv[6] if len(sys.argv)>6 else 1e6):
        L,R,st,key=SM.step(L,R); n+=st
        if n>2e4:
            Ls=('x',tuple(L)) if len(L)<=W else ('c',tuple(L[-W:]))
            bl=tuple(('e',b) if b<BIG else ('p',b%2) for b in R[:KEEP])
            init.add(('E',Ls,(bl,'R' if len(R)>KEEP else 'B')))
    init=list(init); print('init states',len(init))
    while True:
      seen=set(init); PAR={x:None for x in init}; todo=list(init); n=0; restart=False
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
                  if len(w)<K and w not in SUBS: SUBS.add(w); print('learn short',w,(a,CUR[0]) if os.environ.get('DBG2') else '',flush=True)
                  restart=True; break
              print('BAD',a); print('pruned',dict(PRUNED)); sys.exit(1)
          for t in nxt:
              if t not in seen: seen.add(t); PAR[t]=s; todo.append(t)
          if n%2000==0: print(n,len(seen),len(todo),flush=True)
      if restart: continue
      print('CLOSED',len(seen),'pruned',dict(PRUNED)); print(sorted(ALLOWED)); print(sorted(PREF))
      def fs(x): return '%s %s%s | %s'%(x[0],'' if x[1][0]=='x' else '..',''.join(map(str,x[1][1])),' '.join(str(b[1]) if b[0]=='e' else 'B'+str(b[1]) for b in x[2][0])+(' R' if x[2][1]=='R' else ''))
      key={ (x[0],''.join(map(str,x[1][1])),x[1][0],x[2]):x for x in PAR}
      for k,v in PRUNEX.items():
          print('PRUNE',k,'<-',v)
          x=key.get(v); i=0
          while x is not None and i<30: print('     ',fs(x)); x=PAR[x]; i+=1
      break
