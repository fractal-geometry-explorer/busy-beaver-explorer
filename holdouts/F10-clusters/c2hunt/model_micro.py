"""Rule-by-rule check of model.py on the machine itself.

Every model state is an exact configuration (tape, head, state).  For a state s this runs the machine from the
configuration of s and checks that it reaches the configuration of model.step(s).

    python3 model_micro.py [SEED N SCALE]    N random states of every kind, lengths up to 9 * SCALE
    python3 model_micro.py show P '5 |' 3 4 '| 6'      print the turns from one state (kind L K m R)
"""
import sys, random, model
from sweeps import T, toks as show
G = {'|': 0, 'y': 2, 'x': 3}

def cells(toks):
    """Tape cells of a token list, starting at its first 1; also the cell index of each token's start."""
    c = [1]; at = []
    for t in toks:
        at.append(len(c) - 1)                 # index of the 1 that the token hangs on
        if isinstance(t, int): c += [0, 1] * t
        else: c += [0] * G[t] + [1]
    return c, at

def config(s):
    k = s[0]
    if k == 'EV2':
        c, _ = cells(s[1]); return (dict((i + 2, 1) for i, v in enumerate(c) if v), 0, 2)
    _, L, K, m, R = s
    left = list(L) + ([K] if K else [])
    mid = ['|', m, 'x'] if k == 'P' else ['y', m, 'x']
    if m == 0: mid = [mid[0], 'x']
    c, at = cells(left + mid + list(R))
    p = at[len(left)] + (0 if k == 'P' else 1)
    return (dict((i, 1) for i, v in enumerate(c) if v), p, 3 if k == 'P' else 4)

def norm(cfg):
    tape, p, q = cfg; lo = min(tape)
    return (frozenset(i - lo for i in tape), p - lo, q)

def reach(s, t, maxsteps=200000, trace=False):
    tape, p, q = config(s); tape = dict(tape); d = 0
    halt = t[0] == 'HALT'; goal = None if halt else norm(config(t))
    for n in range(maxsteps):
        if n and not halt and (frozenset(tape), p, q) == (frozenset(i + min(tape) for i in goal[0]), goal[1] + min(tape), goal[2]): return n
        r = T[q, tape.get(p, 0)]
        if r is None: return n if halt else 'HALT'
        w, mv, nq = r
        if trace and mv != d: print(n, show(tape, p, q, mv)); d = mv
        if w: tape[p] = 1
        else: tape.pop(p, None)
        p += mv; q = nq
    return None

SC = int(sys.argv[3]) if len(sys.argv) > 3 and sys.argv[1] != 'show' else 1
ri = lambda a, b: random.randint(a, b * SC)

def rnd_list(nmax=3):
    t = []
    for i in range(random.randint(0, nmax)):
        t += [ri(1, 7), random.choice(['|', '|', 'y'])]
    return t

if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'show':
        P = lambda x: [int(u) if u.isdigit() else u for u in x.split()]
        s = (sys.argv[2], P(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), P(sys.argv[6]) if len(sys.argv) > 6 else [])
        print(s); reach(s, ('EV2', [1]), int(sys.argv[7]) if len(sys.argv) > 7 else 3000, True); sys.exit()
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    import collections
    C = collections.Counter(); ex = {}
    for it in range(int(sys.argv[2]) if len(sys.argv) > 2 else 3000):
        kind = random.choice(['EV2', 'P', 'W'])
        if kind == 'EV2':
            t = rnd_list(); s = ('EV2', [ri(1, 5), random.choice(['|', 'y'])] + t + [ri(1, 9)] + random.choice([[], [], ['x']]))
        else:
            L = rnd_list(2)
            if random.random() < .3: L = ['|'] + L
            if random.random() < .15: L = L + [ri(1, 6), '|', '|']
            R = random.choice([[], [], [ri(1, 6)], ['|', ri(1, 6)], [ri(1, 5), '|', ri(1, 6)], ['|', ri(1, 6), 'x']])
            s = (kind, L, ri(0 if kind == 'P' else 1, 8), ri(0, 9), R)
        try: t = model.step(s)
        except model.Unknown as e: C['no rule: ' + str(e.args[0])] += 1; continue
        except Exception as e: C['error ' + type(e).__name__] += 1; ex.setdefault('error', s); continue
        r = reach(s, t, 200000 * SC * SC)
        key = kind + ' ' + ('ok' if isinstance(r, int) else 'halts first' if r == 'HALT' else 'NOT REACHED')
        C[key] += 1; ex.setdefault(key, (s, t))
    for k, v in sorted(C.items()): print(v, k, ex.get(k, '') if 'NOT' in k or 'halt' in k or 'error' in k else '')
