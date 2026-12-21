"""Seeds: abstract configurations from real long turns; coverage test."""
import subprocess, sys
sys.path.insert(0, '/home/user/t25')
from absrun import *
from parse import tokL, tokR
from start import runs_abs
LC = tuple(tokens('1 1 1 0 (110110)^k'))
L0 = (1, 1, 1, 0)
RF = tuple(tokens('(001001)^k 0 0 0 1'))
R0 = (0, 0, 0, 1)
def _reg(out, tmpl):
    if out and isinstance(out[-1], Region) and out[-1].tmpl == tmpl:
        out[-1] = Region(name='R', tmpl=tmpl, lo=out[-1].lo + 1); return
    out.append(Region(name='R', tmpl=tmpl))
def abs_left(L):
    t = tokL(L); out = []; j = 0
    while j < len(t):
        if t[j] == 'd':
            m = 0; k = j + 1
            while k < len(t) and t[k] == 'c': m += 1; k += 1
            if m % 2 == 0: _reg(out, LC)
            else: out += [1, 1, 1, 0] + runs_abs((1, 1, 0), m)
            j = k
        elif t[j] == 'c':
            m = 0; k = j
            while k < len(t) and t[k] == 'c': m += 1; k += 1
            out += runs_abs((1, 1, 0), m); j = k
        else: out.append(int(t[j])); j += 1
    return [Blank()] + out
def abs_right(R):
    t = tokR(R); out = []; j = 0
    items = []
    while j < len(t):
        if t[j] == 'a':
            m = 0; k = j
            while k < len(t) and t[k] == 'a': m += 1; k += 1
            items.append(('a', m)); j = k
        else: items.append((t[j],)); j += 1
    i = 0
    while i < len(items):
        it = items[i]
        if it[0] == 'a' and it[1] % 2 == 0 and i + 1 < len(items) and items[i + 1] == ('b',):
            _reg(out, RF); i += 2; continue
        if it == ('b',) and (out and isinstance(out[-1], Region) and out[-1].tmpl == RF or i + 1 < len(items) and items[i + 1] == ('b',)):
            _reg(out, RF); i += 1; continue
        if it[0] == 'a': out += runs_abs((0, 0, 1), it[1])
        elif it[0] == 'b': out += [0, 0, 0, 1]
        else: out.append(int(it[0]))
        i += 1
    return out + [Blank()]
def seeds_at(steps):
    o = subprocess.run(['/home/user/t25/snap'] + [str(s) for s in steps], capture_output=True, text=True).stdout.splitlines()
    out = []
    for line in o:
        p = line.split(); st = p[1]; L, R = p[3].split('|'); R = R.rstrip('0')
        out.append(Config(abs_left(L), STATES.index(st), abs_right(R)))
    return out

# ---------- canonical form and coverage
def flat_consts(seq):
    out = []
    for t in seq:
        if isinstance(t, Rep) and not t.n.c: out += list(t.word) * t.n.k
        elif isinstance(t, Rep) and t.n.k > 0:
            # (w)^(v+c) -> w^c (w)^v   [constants moved out as literals, to the left]
            out += list(t.word) * t.n.k; out.append(Rep(t.word, Lin(0, dict(t.n.c))))
        else: out.append(t)
    return out
def rot_left(seq):
    a = flat_consts(seq); changed = True
    while changed:
        changed = False
        for i in range(1, len(a)):
            t = a[i]
            if isinstance(t, Rep) and isinstance(a[i - 1], int) and a[i - 1] == t.word[-1]:
                x = a[i - 1]; a[i - 1:i + 1] = [Rep((x,) + tuple(t.word[:-1]), t.n), x]; changed = True; break
    return a
def covers(seed, res):
    """seed, res: canonical token lists. seed's Rep counts are single-var (fresh) linear; res counts any Lin."""
    if len(seed) != len(res): return False
    m = {}
    for a, b in zip(seed, res):
        if isinstance(a, Rep):
            if not isinstance(b, Rep) or a.word != b.word: return False
            if len(a.n.c) != 1: return a.n == b.n
            (v, c), = a.n.c.items()
            if any(x < 0 for x in b.n.c.values()) or not b.n.c: return False
            if c != 1:
                if any(x % c for x in b.n.c.values()): return False
            if v in m and m[v] != b.n: return False
            m[v] = b.n
        elif isinstance(a, Region):
            if not isinstance(b, Region) or a.tmpl != b.tmpl: return False
        else:
            if a != b and not (isinstance(a, Blank) and isinstance(b, Blank)): return False
    return True
