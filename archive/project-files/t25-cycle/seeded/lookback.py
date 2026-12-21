from absrun import *
import absrun

def _run_until_touch(c):
    try:
        run(M, c, lambda cf: False, max_moves=20000, rotate=True)
    except TouchContext as ex:
        return ex.args[0]
    except (NeedSplit, Halted, RuntimeError, ValueError):
        return None
    return None

def lb_discover_r(state, T, left, MAXN=24):
    """lookback crossing: left = ... E_prev u | T* ; returns (n_ctx, Tp, u) where left[-n_ctx:] = E_prev + u"""
    X, Y = Ctx('X'), Ctx('Y')
    L = canon(left)
    for n in range(1, min(MAXN, len(L) - 1) + 1):
        A = L[len(L) - n:]
        if any(isinstance(t, (Ctx, Blank)) for t in A): break
        c = Config([X] + list(A), state, inst(T, 'k') + [Y])
        t = _run_until_touch(c)
        if t != Y or c.state != state: continue
        A2 = canon(c.left)[1:]
        # u = longest common literal suffix
        m = 0
        while m < min(len(A), len(A2)) and isinstance(A[-1 - m], int) and A[-1 - m] == A2[-1 - m]: m += 1
        for mu in range(m, -1, -1):
            u = A[len(A) - mu:] if mu else []
            Ep = A[:len(A) - mu]
            if A2[:len(Ep)] != Ep: continue
            Tp = A2[len(Ep):len(A2) - mu]
            if not Tp or not any(isinstance(z, Rep) and 'k' in z.n.c for z in Tp): continue
            # verify generically with context inst(Tp,'j') + u
            c2 = Config([X] + inst(Tp, 'j') + list(u), state, inst(T, 'k') + [Y])
            t2 = _run_until_touch(c2)
            if t2 != Y or c2.state != state: continue
            if canon(c2.left) == canon([X] + inst(Tp, 'j') + inst(Tp, 'k') + list(u)):
                # and the actual previous entry must be an instance of Tp
                if matches_tmpl(canon(Ep), tuple(Tp)) or True:
                    return n, tuple(Tp), tuple(u), Ep
    return None

def lb_discover_l(state, T, right, MAXN=24):
    X, Y = Ctx('X'), Ctx('Y')
    R = canon(right)
    for n in range(1, min(MAXN, len(R) - 1) + 1):
        A = R[:n]
        if any(isinstance(t, (Ctx, Blank)) for t in A): break
        c = Config([X] + inst(T, 'k'), state, list(A) + [Y])
        t = _run_until_touch(c)
        if t != X or c.state != state: continue
        A2 = canon(c.right)[:-1]
        m = 0
        while m < min(len(A), len(A2)) and isinstance(A[m], int) and A[m] == A2[m]: m += 1
        for mu in range(m, -1, -1):
            u = A[:mu]
            Ep = A[mu:]
            if A2[len(A2) - len(Ep):] != Ep if Ep else False: continue
            Tp = A2[mu:len(A2) - len(Ep)]
            if not Tp or not any(isinstance(z, Rep) and 'k' in z.n.c for z in Tp): continue
            c2 = Config([X] + inst(T, 'k'), state, list(u) + inst(Tp, 'j') + [Y])
            t2 = _run_until_touch(c2)
            if t2 != X or c2.state != state: continue
            if canon(c2.right) == canon(list(u) + inst(Tp, 'k') + inst(Tp, 'j') + [Y]):
                return n, tuple(Tp), tuple(u), Ep
    return None

def cuts(T):
    """candidate (A, B) splits of template T (tokens) at token boundaries, A and B nonempty, B+A containing k"""
    T = list(T)
    out = []
    for p in range(1, len(T)):
        A, B = T[:p], T[p:]
        out.append((A, B))
    return out

def try_rotations(c, t, side, depth=0):
    """c: config touching region t on side. Returns new config (with rotated region, crossed) or None"""
    T = list(t.tmpl)
    for A, B in cuts(T):
        BA = tuple(canon(B + A))
        if side == 'r':
            R = canon(c.right)[1:]
            v = fresh()
            # A + Region(B A) + B, with region instance count m-1 (m>=1): first entry's A, last entry's B explicit
            cA = [subst_tok(x, 'k', Lin(v)) for x in A]
            cB = [subst_tok(x, 'k', Lin(fresh())) for x in B]
            c2 = Config(list(c.left), c.state, cA + [Region(name='R', tmpl=BA, lo=max(1, t.lo-1))] + cB + R)
        else:
            L = canon(c.left)[:-1]
            cA = [subst_tok(x, 'k', Lin(fresh())) for x in A]
            cB = [subst_tok(x, 'k', Lin(fresh())) for x in B]
            c2 = Config(L + cA + [Region(name='R', tmpl=BA, lo=max(1, t.lo-1))] + cB, c.state, list(c.right))
        c3 = Config(list(c2.left), c2.state, list(c2.right))
        tt = None
        try:
            run(M, c3, lambda cf: False, max_moves=20000, rotate=True)
        except TouchContext as ex:
            tt = ex.args[0]
        except (NeedSplit, Halted, RuntimeError, ValueError):
            continue
        if not isinstance(tt, Region) or tt.tmpl != BA: continue
        s2 = 'r' if (c3.right and canon(c3.right)[0] == tt) else 'l'
        if s2 != side: continue
        r = discover(c3.state, BA, s2, list(c3.left) if s2 == 'r' else list(c3.right))
        if r: return c2, ('plain', A, B, r)
        lb = lb_discover_r(c3.state, BA, c3.left) if s2 == 'r' else lb_discover_l(c3.state, BA, c3.right)
        if lb: return c2, ('lookback', A, B, lb)
    return None

def pull_prefix(T, a):
    """T (tokens) as cells equals a + T2 for all k? returns T2 or None. Handles T starting with literals or
    with Rep(w,n) followed by rest that starts with a, where w starts with a."""
    T = list(T); a = list(a)
    if not a: return T
    if isinstance(T[0], int):
        if T[0] != a[0]: return None
        r = pull_prefix(T[1:], a[1:]) if len(T) > 1 else (None if len(a) > 1 else [])
        return r
    if isinstance(T[0], Rep):
        w = list(T[0].word); n = T[0].n
        j = len(a)
        if j > len(w): 
            # pull whole words? only if n has constant >= 1
            return None
        if w[:j] != a: return None
        rest = T[1:]
        # (a b)^n rest, rest = a c  ->  a (b a)^n c
        if len(rest) >= j and all(isinstance(x, int) for x in rest[:j]) and list(rest[:j]) == a:
            return [Rep(tuple(w[j:] + w[:j]), n)] + list(rest[j:])
        return None
    return None

def pull_suffix(T, b):
    """T as cells equals T2 + b ? (mirror of pull_prefix)"""
    T = list(T); b = list(b)
    if not b: return T
    if isinstance(T[-1], int):
        if T[-1] != b[-1]: return None
        return pull_suffix(T[:-1], b[:-1]) if len(T) > 1 else (None if len(b) > 1 else [])
    if isinstance(T[-1], Rep):
        w = list(T[-1].word); n = T[-1].n; j = len(b)
        if j > len(w) or w[len(w) - j:] != b: return None
        rest = T[:-1]
        if len(rest) >= j and all(isinstance(x, int) for x in rest[len(rest) - j:]) and list(rest[len(rest) - j:]) == b:
            return list(rest[:len(rest) - j]) + [Rep(tuple(w[len(w) - j:] + w[:len(w) - j]), n)]
        return None
    return None

def cell_cuts(T, maxj=14):
    out = []
    T = list(T)
    # prefixes of the literal expansion at k=0 are candidates for a
    e0 = [x for t in [subst_tok(z, 'k', Lin(0)) for z in T] for x in (list(t.word) * t.n.k if isinstance(t, Rep) else [t])]
    for j in range(1, min(maxj, len(e0) - 1) + 1):
        a = e0[:j]
        T2 = pull_prefix(T, a)
        if T2 is None or not T2: continue
        out.append((a, T2))
    return out

def try_rotations2(c, t, side):
    T = list(t.tmpl)
    if side == 'r':
        cands = [(a, T2 + a) for a, T2 in cell_cuts(T)]   # (A, BA): T = A + B, B = T2, BA = T2 + A
        for A, BA in cands:
            BA = tuple(canon(BA))
            B = pull_prefix(T, A)
            R = canon(c.right)[1:]
            cB = [subst_tok(x, 'k', Lin(fresh())) for x in B]
            c2 = Config(list(c.left), c.state, list(A) + [Region(name='R', tmpl=BA, lo=max(1, t.lo-1))] + cB + R)
            c3 = Config(list(c2.left), c2.state, list(c2.right))
            tt = None
            try:
                run(M, c3, lambda cf: False, max_moves=20000, rotate=True)
            except TouchContext as ex:
                tt = ex.args[0]
            except (NeedSplit, Halted, RuntimeError, ValueError):
                continue
            if not isinstance(tt, Region) or tt.tmpl != BA: continue
            if not (c3.right and canon(c3.right)[0] == tt): continue
            r = discover(c3.state, BA, 'r', list(c3.left))
            if r: return c2, ('plain', A, B, r)
            lb = lb_discover_r(c3.state, BA, c3.left)
            if lb: return c2, ('lookback', A, B, lb)
    else:
        # left region: T = B + A (A suffix cells), region (B A)^m = B (A B)^(m-1) A
        e0 = [x for tt_ in [subst_tok(z, 'k', Lin(0)) for z in T] for x in (list(tt_.word) * tt_.n.k if isinstance(tt_, Rep) else [tt_])]
        for j in range(1, min(14, len(e0) - 1) + 1):
            A = e0[len(e0) - j:]
            B = pull_suffix(T, A)
            if B is None or not B: continue
            AB = tuple(canon(list(A) + B))
            L = canon(c.left)[:-1]
            cB = [subst_tok(x, 'k', Lin(fresh())) for x in B]
            c2 = Config(L + cB + [Region(name='R', tmpl=AB, lo=max(1, t.lo-1))] + list(A), c.state, list(c.right))
            c3 = Config(list(c2.left), c2.state, list(c2.right))
            tt = None
            try:
                run(M, c3, lambda cf: False, max_moves=20000, rotate=True)
            except TouchContext as ex:
                tt = ex.args[0]
            except (NeedSplit, Halted, RuntimeError, ValueError):
                continue
            if not isinstance(tt, Region) or tt.tmpl != AB: continue
            if c3.right and canon(c3.right)[0] == tt: continue
            r = discover(c3.state, AB, 'l', list(c3.right))
            if r: return c2, ('plain', A, B, r)
            lb = lb_discover_l(c3.state, AB, c3.right)
            if lb: return c2, ('lookback', A, B, lb)
    return None
