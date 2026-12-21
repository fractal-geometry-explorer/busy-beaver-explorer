"""Landing test by sampling: instantiate a symbolic configuration with small random values, abstract the concrete
tape the way the seeds were made, and look the shape up."""
import random, re
from seeds import *
def _lin(l, env, rng):
    v = l.k
    for x, a in l.c.items():
        if x not in env: env[x] = rng.randint(0, 3)
        v += a * env[x]
    return v
def cells(seq, env, rng):
    out = []
    for t in seq:
        if isinstance(t, int): out.append(t)
        elif isinstance(t, Rep):
            n = _lin(t.n, env, rng)
            if n < 0: return None
            out += list(t.word) * n
        elif isinstance(t, Region):
            for _ in range(rng.randint(t.lo, t.lo + 2)):
                e2 = {'k': rng.randint(0, 3)}
                for z in t.tmpl:
                    if isinstance(z, int): out.append(z)
                    else:
                        n = _lin(z.n, e2, rng)
                        if n < 0: return None
                        out += list(z.word) * n
        elif isinstance(t, Blank): pass
        else: return None
    return out
def shape_key(c, rng, keyf):
    env = {}
    L = cells(c.left, env, rng); R = cells(c.right, env, rng)
    if L is None or R is None: return None
    Ls = ''.join(map(str, L)).lstrip('0'); Rs = ''.join(map(str, R)).rstrip('0')
    cc = Config(abs_left(Ls), c.state, abs_right(Rs))
    return re.sub(r'>=\d+', '', re.sub(r'n\d+', 'n', keyf(cc)))
