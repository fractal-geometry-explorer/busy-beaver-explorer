"""The rules of the block list of 1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---, each one a lemma about the machine.

A rule says: the state on the left reaches the state on the right (or the machine halts), for all values of the
variables above their bounds.  WALL stands for any tokens: the proof never looks behind it.  The states are those
of lemmas.cfg:  EV2, P (pinch), W (walk), S (sweep), B (walk against the blank end), M (after a merge).

    python3 rules.py prove        prove every rule with prover.py
    python3 rules.py check [N]    the rules, applied one at a time, against model.py on N random states
"""
import sys, random
from prover import E, Fail, reach
from lemmas import cfg
W = 'WALL'
def V(n): return E(0, {n: 1})
K, m, r, b, Q, k, a, B = map(V, 'KmrbQkaB')
RULES = []
def rule(name, bounds, lhs, rhs): RULES.append((name, bounds, lhs, rhs))
def st(kind, L=(), K=0, m=0, R=()): return (kind, list(L), K, m, list(R))

# the sweep to the right
rule('start',        {'a': 0},         st('EV2', R=[a, W]),                 st('S', ['|'], 0, a, [W]))
rule('sweep |',      {'k': 0, 'b': 1}, st('S', [W], 0, k, ['|', b, W]),     st('S', [W, k + 1, '|'], 0, b - 1, [W]))
rule('sweep | | halt', {'k': 0},       st('S', [W], 0, k, ['|', '|', W]),   'HALT')
for nm, bd, k0 in (('', {'k': 1}, k), (' k=0', {}, 0)):
    rule('sweep lone 1' + nm, bd, st('S', [W], 0, k0, ['|']), st('W', [W], k0, 0, []))
    for mk, kind in (('|', 'P'), ('y', 'W')):
        rule('sweep end ' + mk + nm, bd,            st('S', [W, mk], 0, k0, []),          st(kind, [W], 0, k0, []))
        rule('sweep y ' + mk + nm,   dict(bd, r=0), st('S', [W, mk], 0, k0, ['y', r, W]), st(kind, [W], 0, k0, ['|', r, W]))
        rule('sweep x ' + mk + nm,   dict(bd, r=0), st('S', [W, mk], 0, k0, ['x', r, W]), st(kind, [W], 0, k0, [r + 1, W]))
# the pinch
for nm, bd, L, K0 in (('', {'K': 1}, [W], K), (' K=0 blank', {}, [], 0), (' K=0 y', {}, [W, 'y'], 0),
                      (' K=0 x', {}, [W, 'x'], 0)):
    rule('pinch bounce' + nm,     dict(bd, m=1, r=0), st('P', L, K0, m + 2, [r, W]), st('P', L, K0 + 1, m, [r + 1, W]))
    rule('pinch last bounce' + nm, dict(bd, r=0),     st('P', L, K0, 2, [r, W]),     st('P', L, K0 + 1, 0, [r + 1, W]))
    rule('pinch odd end' + nm,    dict(bd, r=0),      st('P', L, K0, 1, [r, W]),     st('S', L + [K0, 'y'], 0, r + 1, [W]))
for nm, bd, K0 in (('', {'K': 1}, K), (' K=0', {}, 0)):
    if nm == '':   # K = 0 here is the pinch under | | with m = 0, which never comes up
        rule('pinch even end |', dict(bd, r=0), st('P', [W, '|'], K0, 0, [r, W]), st('P', [W], 0, K0, ['|', r, W]))
    rule('pinch even end y' + nm, dict(bd, r=0), st('P', [W, 'y'], K0, 0, [r, W]), st('W', [W], 0, K0, ['|', r, W]))
    rule('pinch even end blank' + nm, dict(bd, r=0), st('P', [], K0, 0, [r, W]),   st('B', [], 0, K0, ['|', r, W]))
rule('pinch under | |', {'Q': 1, 'm': 1}, st('P', [W, Q, '|'], 0, m, [W]), st('M', [W], 0, Q, ['y', m - 1, 'x', W]))
rule('pinch under | | at the blank end halt', {'m': 1}, st('P', ['|'], 0, m, [W]), 'HALT')
# the walk
rule('walk bounce', {'K': 0, 'a': 0, 'r': 0}, st('W', [W], K, a + 1, [r, W]), st('W', [W], K, a, [r + 1, W]))
rule('walk merge',     {'K': 1, 'r': 0}, st('W', [W], K, 0, [r, W]), st('M', [W], 0, K + r + 3, [W]))
rule('walk merge K=0', {'r': 0},         st('W', [W], 0, 0, [r, W]), st('M', [W], 0, r + 3, [W]))
# after a merge
rule('merged at blank end',  {'B': 1}, st('M', [], 0, B, [W]),         st('EV2', R=[B, W]))
rule('merged under | at blank end', {'B': 1}, st('M', ['|'], 0, B, [W]), st('EV2', R=[B + 1, W]))
rule('merged under | | at blank end', {'B': 1}, st('M', ['|', '|'], 0, B, []), st('B', [], 0, B, []))
rule('merged under Q | after |', {'B': 1, 'Q': 1}, st('M', [W, '|', Q, '|'], 0, B, [W]), st('P', [W], 0, Q - 1, [B, W]))
rule('merged under Q | after y', {'B': 1, 'Q': 1}, st('M', [W, 'y', Q, '|'], 0, B, [W]), st('W', [W], 0, Q - 1, [B, W]))
rule('merged under Q | at blank end', {'B': 1, 'Q': 1}, st('M', [Q, '|'], 0, B, [W]),    st('B', [], 0, Q - 1, [B, W]))
rule('merged under Q | |', {'B': 1, 'Q': 1}, st('M', [W, Q, '|', '|'], 0, B, [W]), st('S', [W, Q - 1, 'y'], 0, B, [W]))
rule('merged under y',     {'B': 1},         st('M', [W, 'y'], 0, B, [W]),         st('S', [W, '|', '|'], 0, B, [W]))
# the walk against the blank end
rule('blank bounce', {'m': 0, 'r': 0}, st('B', [], 0, m + 1, [r, W]), st('B', [], 0, m, [r + 1, W]))
rule('blank end',    {'k': 0},         st('B', [], 0, 0, [k, W]),     st('EV2', R=[k + 2, W]))

class NoRule(Exception): pass

def norm(s):
    """Normal form of a state with numbers in it: empty blocks dropped, neighbouring blocks joined."""
    if s == 'HALT': return s
    kind, L, K, m, R = s
    def tidy(x):
        out = []
        for t in x:
            if t == 0: continue
            if isinstance(t, int) and out and isinstance(out[-1], int): out[-1] += t
            else: out.append(t)
        return out
    L = tidy(L); R = tidy(R)
    if kind in ('P', 'W') and L and isinstance(L[-1], int): K += L.pop()
    return (kind, L, K, m, R)

def _num(p, x, env):
    """Match the pattern number p (a constant or variable + constant) with the number x."""
    if not isinstance(p, E): return env if p == x else None
    if p.const(): return env if p.c == x else None
    (v, c), = p.v.items(); assert c == 1
    val = x - p.c
    if val < E.LB.get(v, 0) or env.get(v, val) != val: return None
    return dict(env, **{v: val})

def _seq(pat, xs, env, open_end):
    """Match the tokens pat with the start of xs (all of xs unless open_end); returns (env, rest) or None."""
    if not pat: return (env, xs) if open_end or not xs else None
    p = pat[0]
    if isinstance(p, str):
        if xs and xs[0] == p: return _seq(pat[1:], xs[1:], env, open_end)
        return None
    if xs and isinstance(xs[0], int):
        e = _num(p, xs[0], env)
        if e is not None:
            got = _seq(pat[1:], xs[1:], e, open_end)
            if got: return got
    e = _num(p, 0, env)                       # an empty block is no token at all
    return _seq(pat[1:], xs, e, open_end) if e is not None else None

def _val(x, env): return x.c + sum(c * env[v] for v, c in x.v.items()) if isinstance(x, E) else x

def apply(rl, s):
    """The state after the rule rl, or None if its left side does not match s."""
    name, bounds, lhs, rhs = rl
    E.LB = bounds
    if lhs[0] != s[0]: return None
    env = _num(lhs[2], s[2], {})
    env = env if env is None else _num(lhs[3], s[3], env)
    if env is None: return None
    lp = lhs[1]; lw = bool(lp) and lp[0] == W
    got = _seq(lp[lw:][::-1], s[1][::-1], env, lw)
    if not got: return None
    env, lrest = got; lrest = lrest[::-1]
    rp = lhs[4]; rw = bool(rp) and rp[-1] == W
    got = _seq(rp[:len(rp) - rw], s[4], env, rw)
    if not got: return None
    env, rrest = got
    if rhs == 'HALT': return rhs
    L = []
    for t in rhs[1]: L += lrest if t == W else [_val(t, env)]
    R = []
    for t in rhs[4]: R += rrest if t == W else [_val(t, env)]
    assert (W in rhs[1]) == lw and (W in rhs[4]) == rw, name
    return norm((rhs[0], L, _val(rhs[2], env), _val(rhs[3], env), R))

def step(s):
    """One rule applied to the state s (in normal form).  Returns (rule name, next state)."""
    for rl in RULES:
        t = apply(rl, s)
        if t is not None: return rl[0], t
    raise NoRule(s)

def f(n):
    """Ones of the next single tape after the single tape with n ones, by the rules alone (None = halt)."""
    s = norm(('EV2', [], 0, 0, [n - 1]))
    while True:
        s = step(s)[1]
        if s == 'HALT': return None
        if s[0] == 'EV2' and len(s[4]) == 1: return s[4][0] + 1

def prove(rl, trace=False):
    name, bounds, lhs, rhs = rl
    E.LB = dict(bounds)
    a = cfg(*lhs)
    if rhs == 'HALT': return reach(a, None, 5000, trace)
    return reach(a, cfg(*rhs), 20000, trace)

if __name__ == '__main__' and sys.argv[1] == 'prove':
    bad = 0
    for rl in RULES:
        if len(sys.argv) > 2 and sys.argv[2] not in rl[0]: continue
        try: print('proved  %-40s %4d steps' % (rl[0], prove(rl, len(sys.argv) > 3)))
        except Fail as e: bad += 1; print('FAILED  %-40s %s' % (rl[0], e))
    print(len(RULES) - bad, 'of', len(RULES), 'rules proved')

def from_model(s):
    if s[0] == 'HALT': return 'HALT'
    if s[0] == 'EV2': return norm(('EV2', [], 0, 0, list(s[1])))
    return norm((s[0], list(s[1]), s[2], s[3], list(s[4])))

if __name__ == '__main__' and sys.argv[1] == 'check':
    import model
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
    used = {}
    bad = 0
    for n in range(5, N):
        if f(n) != model.f(n): bad += 1; print('f differs at', n)
    print('f(n) by the rules = f(n) by model.py for n = 5 ..', N - 1, ' differences:', bad)
    rnd = random.Random(1); ok = unk = norule = 0
    def toks(n):
        out = []
        for _ in range(n):
            out.append(rnd.randint(1, 9))
            out.append(rnd.choice('||yx|'))
            if rnd.random() < .15: out.append('|')
        if out and rnd.random() < .5: out.pop()
        if rnd.random() < .3: out = out[1:]
        return out
    for _ in range(N * 10):
        kind = rnd.choice(['EV2', 'P', 'W'])
        if kind == 'EV2': s = ('EV2', [rnd.randint(1, 9)] + toks(rnd.randint(0, 3))[1:])
        else:
            L = toks(rnd.randint(0, 3))
            if L and isinstance(L[-1], int): L.pop()
            s = (kind, L, rnd.randint(0, 6), rnd.randint(0, 9), toks(rnd.randint(0, 3)))
        try: goal = from_model(model.step(s))
        except model.Unknown: unk += 1; continue
        t = from_model(s)
        try:
            for _ in range(400):
                nm, t = step(t); used[nm] = used.get(nm, 0) + 1
                if t == goal or t == 'HALT': break
        except NoRule: norule += 1; print('no rule', s, t); continue
        if t == goal: ok += 1
        else: bad += 1; print('DIFFERENT', s, goal, t)
    print('random states: same as model.py', ok, ' model.py has no rule', unk, ' no rule here', norule, ' different', bad)
    print('rules never used:', [r[0] for r in RULES if r[0] not in used])

def tape(s):
    """The machine configuration of a state with numbers in it, written out cell by cell: (state, head, bits)."""
    from prover import T
    G = {'|': '1', 'y': '001', 'x': '0001'}
    def bits(x): return ''.join(G[t] if isinstance(t, str) else '01' * t for t in x)
    kind, L, K, m, R = s
    left = '1' + bits(L + [K]); R = bits(R); u = '01' * m
    if kind == 'EV2': return 2, 0, '001' + R
    if kind == 'B': return 4, 0, '001' + u + '0001' + R
    if kind == 'P': return 3, len(left) - 1, left + '1' + u + '0001' + R
    if kind == 'W': return 4, len(left), left + '001' + u + '0001' + R
    if kind == 'S': return 2, len(left) + 1, left + '11' + u + R
    if kind == 'M': return 0, len(left) - 1, left + '1' + u + R

def canon(q, h, t):
    ones = [i for i, x in t.items() if x]
    lo, hi = min(ones), max(ones)
    return q, h - lo, tuple(t.get(i, 0) for i in range(lo, hi + 1))

if __name__ == '__main__' and sys.argv[1] == 'test':
    # every rule on the plain machine, with random numbers and random tokens behind each WALL
    from prover import T
    rnd = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1); n = 0
    for rl in RULES:
        name, bounds, lhs, rhs = rl
        for _ in range(int(sys.argv[2]) if len(sys.argv) > 2 else 200):
            env = {v: lb + rnd.randint(0, 7) for v, lb in bounds.items()}
            lw = [x for _ in range(rnd.randint(0, 2)) for x in (rnd.randint(0, 5), rnd.choice('|yx'))]
            rw = [x for _ in range(rnd.randint(0, 2)) for x in (rnd.choice('|yx'), rnd.randint(0, 5))]
            def inst(s):
                L = []; R = []
                for t in s[1]: L += lw if t == W else [_val(t, env)]
                for t in s[4]: R += rw if t == W else [_val(t, env)]
                return (s[0], L, _val(s[2], env), _val(s[3], env), R)
            q, h, b0 = tape(inst(lhs)); t = {i: int(x) for i, x in enumerate(b0)}
            goal = None if rhs == 'HALT' else canon(*(lambda g: (g[0], g[1], {i: int(x) for i, x in enumerate(g[2])}))(tape(inst(rhs))))
            for i in range(200000):
                if i and goal is not None and canon(q, h, t) == goal: break
                tr = T[q, t.get(h, 0)]
                if tr is None: break
                t[h], mv, q = tr[0], tr[1], tr[2]; h += mv
            else: raise SystemExit('rule %s fails on the machine with %s %s %s' % (name, env, lw, rw))
            if (tr is None) != (rhs == 'HALT'): raise SystemExit('rule %s: wrong halt with %s %s %s' % (name, env, lw, rw))
            n += 1
    print(n, 'runs of the plain machine, every rule confirmed')
