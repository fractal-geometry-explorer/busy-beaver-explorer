from lookback import *
import absrun

def sim_cases(c, depth=0):
    """run c until TouchContext; on NeedSplit of 'k' split into k=0 and k=k+1 (renaming back). Yields (case, cfg, touched)"""
    try:
        run(M, c, lambda cf: False, max_moves=20000, rotate=True)
    except TouchContext as ex:
        return [((), c, ex.args[0])]
    except NeedSplit as ex:
        vs = list(ex.args[0].n.c)
        if 'k' not in vs or depth >= 2: return None
        out = []
        for e, tag in ((Lin(0), 0), (Lin('k') + 1, 1)):
            c2 = Config(subst(c.left, 'k', e), c.state, subst(c.right, 'k', e)); c2.steps = c.steps
            r = sim_cases(c2, depth + 1)
            if r is None: return None
            out += [((tag,) + cs, cf, t) for cs, cf, t in r]
        return out
    except (Halted, RuntimeError, ValueError):
        return None
    return None

def unshift(Tp, case):
    """case tuple of tags applied in order: tag 1 means k was replaced by k+1 -> map back k := k-1; tag 0 -> k fixed 0"""
    return Tp

def _try2(state, tmpl, side, u):
    X, Y = Ctx('X'), Ctx('Y')
    e = inst(tmpl, 'k')
    c = Config([X] + u, state, e + [Y]) if side == 'r' else Config([X] + e, state, u + [Y])
    res = sim_cases(c)
    if res is None: return None
    tps = []
    for case, cf, t in res:
        if side == 'r':
            if t != Y: return 'more'
            if cf.state != state: return None
            L = canon(cf.left); cu = canon(u) if u else []
            if L[len(L) - len(cu):] != cu or L[0] != X: return None
            Tp = L[1:len(L) - len(cu)]
            if canon(cf.right) != [Y]: return None
        else:
            if t != X: return 'more'
            if cf.state != state: return None
            R = canon(cf.right); cu = canon(u) if u else []
            if R[:len(cu)] != cu or R[-1] != Y: return None
            Tp = R[len(cu):-1]
            if canon(cf.left) != [X]: return None
        if not Tp or any(isinstance(z, Ctx) for z in Tp): return None
        tps.append((case, Tp))
    if len(tps) == 1 and tps[0][0] == (): return tuple(tps[0][1])
    # combine: need Tp(k) with Tp(0)=case(0..) etc. Take the case with most 1s at top-level: (1,) or (1,1)
    # simple handling: cases are (0,) and (1,) [or deeper]; find generic candidate from (1,...) case: substitute k := k-1
    gen = None
    for case, Tp in tps:
        if case and case[0] == 1 and all(x == 1 for x in case):
            d = len(case)
            try:
                cand = canon([subst_tok(z, 'k', Lin('k') - d) for z in Tp])
            except ValueError:
                cand = None
            if cand is None: return None
            gen = cand
    if gen is None: return None
    # check all cases are instances: case tags -> value substitution
    for case, Tp in tps:
        # build substitution: k -> (number of leading 1s) + (k if last tag is 1 else 0)
        ones = 0; zero = False
        for tg in case:
            if tg == 1: ones += 1
            else: zero = True; break
        val = Lin(ones) if zero else Lin('k') + ones
        try:
            g = canon([subst_tok(z, 'k', val) for z in gen])
        except ValueError:
            return None
        if g != canon(Tp): return None
    return tuple(gen)

absrun._try = _try2
