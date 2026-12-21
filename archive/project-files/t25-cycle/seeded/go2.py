import sys, time, collections
from lookback import *
from regroup import regroup2
from start import start_at
from regroup import OPT, absorb_lits, merge_reps, widen_consts
def norm(c):
    A=absorb_lits if OPT['lits'] else (lambda x:x)
    import regroup as _rg
    L=A(regroup2(_rg.make_regions(A(list(canon(c.left))),side='l'),side='l')); R=A(regroup2(_rg.make_regions(A(list(canon(c.right))),side='r'),side='r'))
    pass #L=merge_reps(L,R); R=merge_reps(R,L)
    pass #L=widen_consts(L,R); R=widen_consts(R,L)
    return Config(L, c.state, R)
def key(c):
    L=list(c.left); R=list(c.right)
    vs=toks_vars(L+R); ren={v:f'n{i}' for i,v in enumerate(vs)}
    def rn(seq):
        out=[]
        for t in seq:
            if isinstance(t,Rep): out.append(Rep(t.word, Lin(t.n.k,{ren[v]:a for v,a in t.n.c.items()})))
            else: out.append(t)
        return out
    return tstr(rn(L))+f' {STATES[c.state]}> '+tstr(rn(R))
def handle_touch(c, t):
    side = 'r' if (c.right and canon(c.right)[0] == t) else 'l'
    r = discover(c.state, t.tmpl, side, list(c.left) if side=='r' else list(c.right))
    if r:
        n, tp = r
        if side=='r':
            return [Config(c.left[:len(c.left)-n] + [Region(name='R', tmpl=tp, lo=t.lo)] + c.left[len(c.left)-n:], c.state, canon(c.right)[1:])], 'cross'
        cl = canon(c.left); return [Config(cl[:-1], c.state, c.right[:n] + [Region(name='R', tmpl=tp, lo=t.lo)] + c.right[n:])], 'cross'
    lb = lb_discover_r(c.state, t.tmpl, c.left) if side=='r' else lb_discover_l(c.state, t.tmpl, c.right)
    if lb:
        n, tp, u, ep = lb
        if side=='r':
            L=canon(c.left); return [Config(L[:len(L)-len(u)] + [Region(name='R', tmpl=tp, lo=t.lo)] + list(u), c.state, canon(c.right)[1:])], 'lookback'
        R=canon(c.right); cl=canon(c.left); return [Config(cl[:-1], c.state, list(u) + [Region(name='R', tmpl=tp, lo=t.lo)] + R[len(u):])], 'lookback'
    rr = try_rotations2(c, t, side)
    if rr: return [rr[0]], 'rotate'
    # unfold: region empty, or one instance + region
    if side=='r':
        cr=canon(c.right)[1:]; v=fresh(); w=fresh()
        t2=Region(name='R', tmpl=t.tmpl, lo=max(1,t.lo-1))
        more=[Config(c.left, c.state, inst(t.tmpl,v)+[t2]+cr)]
        return ([Config(c.left, c.state, inst(t.tmpl,w)+cr)] if t.lo<=1 else [])+more, 'unfold'
    cl=canon(c.left); v=fresh(); w=fresh()
    t2=Region(name='R', tmpl=t.tmpl, lo=max(1,t.lo-1))
    more=[Config(cl[:-1]+[t2]+inst(t.tmpl,v), c.state, c.right)]
    return ([Config(cl[:-1]+inst(t.tmpl,w), c.state, c.right)] if t.lo<=1 else [])+more, 'unfold'
def explore2(start, max_events=2000, max_len=80, log=None):
    seen={}; work=collections.deque([start]); halts=[]; stats=collections.Counter(); big=0
    while work and len(seen)<max_events:
        c=work.popleft()
        try: c=norm(c)
        except Exception as e: stats['normerr']+=1; continue
        k=key(c)
        if k in seen: continue
        seen[k]=1
        if len(c.left)+len(c.right)>max_len: big+=1; continue
        c2=Config(list(c.left), c.state, list(c.right))
        try:
            run(M, c2, lambda cf: False, max_moves=200000, rotate=True)
        except Halted:
            halts.append(k); stats['halt']+=1; continue
        except NeedSplit as ex:
            rep=ex.args[0]; vs=list(rep.n.c)
            if not vs: stats['weird']+=1; continue
            v=vs[0]
            for e in (Lin(0), Lin(v)+1):
                work.append(Config(subst(c.left,v,e), c.state, subst(c.right,v,e)))
            stats['split']+=1; continue
        except TouchContext as ex:
            t=ex.args[0]
            if not isinstance(t, Region): stats['ctx?']+=1; continue
            try:
                outs, kind = handle_touch(c2, t)
            except Exception as e:
                stats['herr']+=1; continue
            stats[kind]+=1
            if log: print(kind, k[:200], file=log)
            work.extend(outs)
        except RuntimeError:
            stats['long']+=1
    return seen, halts, stats, big, work
if __name__=='__main__':
    c=start_at(int(sys.argv[1]))
    t0=time.time()
    seen,halts,stats,big,work=explore2(c, int(sys.argv[2]), int(sys.argv[3]), log=open('go2.log','w'))
    print('seen',len(seen),'halts',len(halts),dict(stats),'big',big,'pending',len(work),'%.1fs'%(time.time()-t0))
    for h in halts[:5]: print('HALT from',h)
    lens=collections.Counter(len(k.split()) for k in seen); print(sorted(lens.items())[-8:])
