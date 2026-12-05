"""1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB: the stretches between countdown jumps, as proved rules.

`py/msim.py` jumps countdowns at three *checkpoints*: the head in E on blank tape right of the tape, in A on
`1 1 0 0` (a gap ahead), in E on `1 0 1` (a block of 1s ahead).  Between two checkpoints (when no jump applies) the
run is a short stretch: a fuel change, a death and the parent's step, a spawn.  This script follows the exact run,
and at every checkpoint where no jump applies it generalises the stretch to the next checkpoint: the window of tape
it reads (grown until the symbolic run touches nothing beyond it), every run length in it a variable with the
least lower bound the run needs.  Distinct rules are kept; each is proved in Lean by `bbtools.symtm.prove`.

usage:
  python3 glue.py collect STEPS > glue_rules.txt     the rules met up to STEPS, with how often (start ==> end)
  python3 glue.py lean glue_rules.txt > ../lean/Glue.lean
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import msim
from msim import Sim, Config, Rep, Lin, Blank, M, jump, norm
from bbtools.symtm import Ctx, TouchContext, NeedSplit, Halted, step as sstep, try_cross, try_rotate
W={'10':(1,0),'11':(1,1),'00':(0,0)}
def first_cells(seq,k):
    out=[]
    for t in seq:
        if isinstance(t,int): out.append(t)
        elif isinstance(t,Rep):
            if t.n.is_zero(): continue
            if not t.n.surely_ge(1): return None
            out.extend(t.word*max(1,min(k, t.n.k if t.n.is_const() else 1)))
        elif isinstance(t,Blank): out.extend([0]*k)
        else: return None
        if len(out)>=k: return out[:k]
    return out[:k] if len(out)>=k else None
def ischeck_sym(c):
    if c.state==4:
        if len(c.right)==1 and isinstance(c.right[0],Blank): return True
        f=first_cells(c.right,3)
        return f is not None and f==[1,0,1] and not isinstance(c.right[0],Blank)
    if c.state==0:
        f=first_cells(c.right,4)
        return f is not None and f==[1,1,0,0]
    return False
def symrun(cfg, maxm=20000):
    """run until a checkpoint (not counting the start)"""
    first=True
    for _ in range(maxm):
        if not first and ischeck_sym(cfg): return cfg
        first=False
        x=try_cross(M,cfg)
        if x is None:
            c2=cfg.copy(); rot=try_rotate(c2)
            if rot is not None:
                x=try_cross(M,c2)
                if x is not None:
                    cfg.left,cfg.right,cfg.steps=c2.left,c2.right,c2.steps; continue
            sstep(M,cfg)
    raise RuntimeError('long')
def build(li,ri,state,lo,hi,mins,names):
    """window: left items li[lo:], right items ri[:hi]; counts>=thr become var+min"""
    toks_l=[]; toks_r=[]; env={}
    def conv(its, side, offset):
        out=[]
        for idx,it in enumerate(its):
            if isinstance(it,str): out.extend(int(ch) for ch in it)
            else:
                key=(side,offset+idx)
                m=mins.get(key,1)
                if it[1]<=m: out.append(Rep(W[it[0]],Lin(it[1])))
                else:
                    v=names.setdefault(key,'x%d'%len(names)); env[v]=it[1]-m
                    out.append(Rep(W[it[0]],Lin(v)+m))
        return out
    L=conv(li[lo:],'L',lo); R=conv(ri[:hi],'R',0)
    left=([Blank()] if lo==0 else [Ctx('L')])+L
    right=R+([Blank()] if hi>=len(ri) else [Ctx('R')])
    return Config(left,state,right), env
def find_rep_key(rep, names):
    for k,v in names.items():
        if v in rep.n.vars(): return k
    return None
def generalise(li,st,ri):
    lo=len(li); hi=0; mins={}; names={}
    for it in range(600):
        c,env=build(li,ri,st,lo,hi,mins,names)
        start=c.copy()
        try:
            e=symrun(c)
            return start,e,env
        except TouchContext as ex:
            a=ex.args[0]
            if isinstance(a,Ctx) and a.name=='L': lo-=1
            elif isinstance(a,Ctx) and a.name=='R': hi+=1
            else: return ('ERR','touch '+str(a))
            if lo<0 or hi>len(ri): return ('ERR','window')
        except NeedSplit as ex:
            rep=ex.args[0]; k=find_rep_key(rep,names)
            if k is None: return ('ERR','split?')
            mins[k]=mins.get(k,1)+1
        except (Halted,RuntimeError) as ex:
            return ('ERR',str(ex))
    return ('ERR','iter')


def key(c):
    """the rule's start with its variables renamed in order of appearance"""
    names = {}
    def f(seq):
        out = []
        for t in seq:
            if isinstance(t, Rep):
                vs = sorted(t.n.vars())
                for v in vs:
                    names.setdefault(v, 'v%d' % len(names))
                out.append('(%s)^%s' % (''.join(map(str, t.word)), '+'.join([names[v] for v in vs] + ([str(t.n.k)] if t.n.k else []))))
            else:
                out.append(str(t))
        return ' '.join(out)
    return f(c.left) + ' ' + 'ABCDEF'[c.state] + '> ' + f(c.right)


def collect(N):
    s = Sim(); rules = {}; cnt = {}; n = 0
    while s.steps < N:
        c = s.c
        if ischeck_sym(c):
            if jump(s):
                continue
            li, ri = norm(s.c)
            g = generalise(li, s.c.state, ri)
            if g[0] == 'ERR':
                raise SystemExit("no rule at step %d: %s" % (s.steps, g[1]))
            st, e, env = g
            k = key(st); n += 1
            cnt[k] = cnt.get(k, 0) + 1
            rules.setdefault(k, (st, e))
        s.move()
    print("# %d stretches up to step %d, %d rules" % (n, s.steps, len(rules)))
    for k in sorted(rules, key=lambda k: -cnt[k]):
        st, e = rules[k]
        print("%d | %s ==> %s" % (cnt[k], st, e))


def lean(path):
    from bbtools.symtm import prove, rules_file
    thms = []
    for i, line in enumerate(l for l in open(path) if not l.startswith('#')):
        n, rest = line.split(' | ', 1)
        a, b = rest.strip().split(' ==> ')
        t, _ = prove(M, 'glue%03d' % i, a, b, rotate=True, count_first=True, max_seg=60,
                     doc='Seen %s times: `%s`' % (n, a))
        thms.append(t)
    print(rules_file("Machine", "H2090", thms, "The stretches between the countdown jumps of `py/msim.py` (fuel "
                     "changes, deaths, spawns) as rules for every value of their counts and every tape `L`, `R` "
                     "beyond them: every stretch of the run to 1.37·10^16 steps is one of these. Generated by `py/glue.py`."), end="")


if __name__ == '__main__':
    if sys.argv[1] == 'collect':
        collect(float(sys.argv[2]))
    elif sys.argv[1] == 'lean':
        lean(sys.argv[2])
