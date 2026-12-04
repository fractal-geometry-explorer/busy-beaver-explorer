"""Closed-form era jumps for the base-4 countdown of 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD (and its twins).

On top of py/macro.py (the tick map on (n, xs, ss, tail)).  Read from the head, the word is
    V^x0 c0 V^x1 c1 ... c(K-1) V^xK  (rest)          V = 010,
with every separator c_j one of the four digits r = '0', q = '10', p = '001', s = '1' (values 0, 1, 2, 3).  A tick is
a borrow into c_0; a digit takes a borrow by stepping r->q->p->s->r, and passes it on when it steps s->r.  So the
separators are the digits of a base-4 number V = sum d_j 4^j that each tick increases by one, and the blocks move
with the digit transitions (at c_j between x_j and x_(j+1)):  r->q: x_(j+1)-1,  q->p: x_j-1,  s->r: x_j-1, x_(j+1)+1.
A tick that stops at separator j takes 72n + 6 pos + 182 + 4 j + 10[it stops with q->p] steps, pos the bit position of
c_j, and n grows by 2 per tick.

jump(st, N) does N ticks at once in closed form, when no borrow passes c_(K-1) and every block stays >= 3.
Arrivals at c_j: B_0 = N, B_(j+1) = number of s->r of c_j.  At the k-th arrival at c_j (j >= 1), x_j has lost
[d_(j-1) = 0] to c_(j-1) and cnt(k) = #{u < k : d_j + u = 1 or 3 mod 4} to c_j itself, which gives the bit positions,
hence the steps, as finite sums.
"""
import macro as M

V = '010'
SEPS = ('0', '10', '001', '1')
BIG = 8


def _cnt(d, B, t):
    """number of u in [0, B) with (d + u) % 4 == t"""
    r = (t - d) % 4
    return 0 if B <= r else (B - 1 - r) // 4 + 1


def _sumcnt(d, B):
    """sum over k < B of #{u < k : (d+u) % 4 in {1,3}}  =  sum over u < B, (d+u)%4 in {1,3}, of (B - 1 - u)"""
    tot = 0
    for t in (1, 3):
        r = (t - d) % 4
        if B <= r: continue
        m = (B - 1 - r) // 4 + 1           # u = r + 4i, i < m
        tot += m * (B - 1 - r) - 4 * (m * (m - 1) // 2)
    return tot


def parse(st):
    """canonical prefix: returns (X, D, bK, jlast) or None.  X = blocks x_0..x_K, D = digits d_0..d_(K-1),
    bK = index in xs of the big block that ends the prefix (its trailing glue is not parsed)."""
    n, xs, ss, tail = st
    if xs[0] < BIG: return None
    big = [i for i, x in enumerate(xs) if x >= BIG]
    X = [xs[0]]; D = []; bK = 0
    for m in range(len(big) - 1):
        a, b = big[m], big[m + 1]
        g = ss[a] + ''.join(V * xs[t] + ss[t] for t in range(a + 1, b))
        sol = []
        for c in range(4):
            cs = SEPS[c]
            for i in range(len(g) // 3 + 1):
                if not g.startswith(V * i + cs): continue
                rest = g[3 * i + len(cs):]
                if len(rest) % 3 == 0 and rest == V * (len(rest) // 3):
                    sol.append((c, i, len(rest) // 3))
        if len(sol) != 1: break
        c, i, j = sol[0]
        X[-1] += i; D.append(c); X.append(xs[b] + j); bK = b
    if not D: return None
    return X, D, bK


def plan(X, D, N):
    """effects of N ticks; returns (Xnew, Dnew, steps_without_n_terms_parts) or None if a borrow passes the end"""
    K = len(D)
    B = [N]; c = []
    for j in range(K):
        cj = [_cnt(D[j], B[j], t) for t in range(4)]
        c.append(cj); B.append(cj[3])
    if B[K] != 0: return None
    Xn = list(X)
    for j in range(K):
        Xn[j] -= c[j][1] + c[j][3]
        Xn[j + 1] -= c[j][0] - c[j][3]
    Dn = [(D[j] + B[j]) % 4 for j in range(K)]
    # bit positions: pos for a tick stopping at c_j = 3 x_0 + sum_{i<j} (1 + 3 x_(i+1)), at tick time
    # sum_t pos_t = 3 sum_t x_0(t) + sum_{i>=1} [B_i + 3 sum_{k<B_i} x_i(k-th arrival at c_i)]
    S0 = B[0] * X[0] - _sumcnt(D[0], B[0])
    spos = 3 * S0
    for i in range(1, K):
        if B[i] == 0: break
        Si = B[i] * (X[i] - (1 if D[i - 1] == 0 else 0)) - _sumcnt(D[i], B[i])
        spos += B[i] + 3 * Si
    sj = sum(B[1:K])
    nq = sum(cj[1] for cj in c)
    return Xn, Dn, spos, sj, nq


def maxjump(X, D):
    """largest N with no borrow past the end and every block >= 5 at the end (so >= 3 all along)"""
    K = len(D)
    val = sum(d * 4 ** j for j, d in enumerate(D))
    hi = 4 ** K - 1 - val
    def ok(N):
        p = plan(X, D, N)
        return p is not None and min(p[0]) >= 5
    if hi <= 0 or not ok(1): return 0
    if ok(hi): return hi
    lo = 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(mid): lo = mid
        else: hi = mid
    return lo


def jump(st, N=None, minN=8):
    """advance st (a macro state list) by N ticks in closed form (N = maxjump if None); returns (ticks, steps) or None"""
    p0 = parse(st)
    if p0 is None: return None
    X, D, bK = p0
    if N is None: N = maxjump(X, D)
    if N < minN: return None
    if min(X) < 3: return None
    pl = plan(X, D, N)
    if pl is None or min(pl[0]) < 5: return None
    Xn, Dn, spos, sj, nq = pl
    n, xs, ss, tail = st
    steps = 72 * (N * n + N * (N - 1)) + 182 * N + 6 * spos + 4 * sj + 10 * nq
    st[0] = n + 2 * N
    st[1] = Xn + xs[bK + 1:]
    st[2] = [SEPS[d] for d in Dn] + ss[bK:]
    return N, steps


_jump_plain = jump


def jump(st, N=None, minN=8):
    """as above; also in the other phase of the tick (word 01 W, i.e. xs[0] = 1 and ss[0] = '10'), where every tick
    is W's tick with n - 1 and 90 more steps (macro.shifted): the jump is done on W and wrapped back."""
    r = _jump_plain(st, N, minN)
    if r is not None: return r
    n, xs, ss, tail = st
    if len(xs) < 3 or xs[0] != 1 or ss[0] != '10': return None
    sub = [n - 1, [xs[1] + 1] + xs[2:], ss[1:], tail]
    r = _jump_plain(sub, N, minN)
    if r is None: return None
    Nt, s = r
    if sub[1][0] < 2: return None
    st[0] = sub[0] + 1
    st[1] = [1, sub[1][0] - 1] + sub[1][1:]
    st[2] = ['10'] + sub[2]
    st[3] = sub[3]
    return Nt, s + 90 * Nt
