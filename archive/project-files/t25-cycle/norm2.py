"""Cell-level normaliser: rotate repeats so literals sit to their right, absorb literal copies, then
re-group explicit entries into neighbouring regions (sound widening: instance set grows)."""
from absrun import *

def flat(seq):
    out = []
    for t in seq:
        if isinstance(t, Rep) and not t.n.c:
            out += list(t.word) * t.n.k
        else:
            out.append(t)
    return out

def rot(seq):
    a = flat(seq)
    changed = True
    while changed:
        changed = False
        for i in range(1, len(a)):
            t = a[i]
            if isinstance(t, Rep) and isinstance(a[i-1], int) and a[i-1] == t.word[-1]:
                x = a[i-1]
                a[i-1:i+1] = [Rep((x,) + tuple(t.word[:-1]), t.n), x]
                changed = True; break
        if changed: continue
        for i, t in enumerate(a):
            if not isinstance(t, Rep): continue
            w = list(t.word); L = len(w)
            if i + 1 < len(a) and isinstance(a[i+1], Rep) and a[i+1].word == t.word:
                a[i:i+2] = [Rep(t.word, t.n + a[i+1].n)]; changed = True; break
            if a[i+1:i+1+L] == w and all(isinstance(z, int) for z in a[i+1:i+1+L]):
                a[i:i+1+L] = [Rep(t.word, t.n + 1)]; changed = True; break
    return a

def match_inst(seg, ctmpl):
    """seg (atoms) an instance of canonical template (atoms with k)? coefficient of k must match, extra const >=0
    and divisible; one var (or none)."""
    if len(seg) != len(ctmpl): return False
    val = None   # value of k as Lin
    for a, b in zip(seg, ctmpl):
        if isinstance(b, Rep):
            if not isinstance(a, Rep) or a.word != b.word: return False
            ck = b.n.c.get('k', 0); d = b.n.k
            if ck == 0:
                if a.n != b.n: return False
                continue
            # a.n = ck*val + d
            r = a.n + (-d)
            if any(c % ck for c in r.c.values()) or r.k % ck or r.k < 0: return False
            v = Lin(r.k // ck, {x: c // ck for x, c in r.c.items()})
            if val is not None and v != val: return False
            val = v
        else:
            if a != b: return False
    return True

def regroup(seq):
    a = rot(seq)
    regs = {t.tmpl: t for t in a if isinstance(t, Region)}
    ctm = {T: rot(list(T)) for T in regs}
    changed = True
    while changed:
        changed = False
        for i in range(len(a) - 1):
            if isinstance(a[i], Region) and isinstance(a[i+1], Region) and a[i].tmpl == a[i+1].tmpl:
                del a[i+1]; changed = True; break
        if changed: continue
        for i, t in enumerate(a):
            if not isinstance(t, Region): continue
            C = ctm[t.tmpl]; L = len(C)
            if i - L >= 0 and match_inst(a[i-L:i], C):
                a[i-L:i+1] = [t]; changed = True; break
            if match_inst(a[i+1:i+1+L], C):
                a[i:i+1+L] = [t]; changed = True; break
        if changed: continue
        # two adjacent explicit instances of a template -> region (only for templates already present)
    return a
