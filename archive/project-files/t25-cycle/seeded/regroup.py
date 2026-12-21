"""Exact regrouping: an explicit stretch of tokens next to a region is absorbed when, as a cell string, it equals one
instance of the region's template for some value of its parameter (checked through a canonical form)."""
from absrun import *
OPT={"const":False,"left":False,"brk":True,"lits":True}

def cform(seq):
    """Canonical form of a token list with at most one non-constant Rep (single variable, coefficient c):
    (prefix cells, word, var, coef, suffix cells, const) where the string is prefix (word)^(coef*var + const) suffix
    with const folded into the literals and the repeat pushed as far left as possible. None if not of that kind."""
    cells_before = []; rep = None; cells_after = []
    for t in seq:
        if isinstance(t, Rep):
            if not t.n.c:
                (cells_after if rep else cells_before).extend(list(t.word) * t.n.k); continue
            if rep is not None or len(t.n.c) != 1: return None
            rep = t
        elif isinstance(t, int):
            (cells_after if rep else cells_before).append(t)
        else:
            return None
    if rep is None: return ('const', tuple(cells_before))
    (v, co), = rep.n.c.items()
    w = list(rep.word) * co      # (w)^(co*v) = (w^co)^v
    pre = cells_before + list(rep.word) * rep.n.k
    suf = cells_after
    if rep.n.k < 0: return None
    # push left: while pre ends with the last cell of w, rotate
    while pre and pre[-1] == w[-1]:
        x = pre.pop(); w = [x] + w[:-1]; suf = [x] + suf
    # minimal period of w
    n = len(w)
    for p in range(1, n + 1):
        if n % p == 0 and w == w[:p] * (n // p):
            break
    return ('rep', tuple(pre), tuple(w), v, n // p, tuple(suf))

def inst_match(seg, tmpl):
    """Is the token list seg one instance of template tmpl (variable 'k') for all values of seg's variable?
    Returns True/False."""
    a = cform(seg)
    if a is None: return False
    if a[0] == 'const':
        if not OPT['const']: return False
        # concrete instance: try k = 0..40
        for kk in range(0, 41):
            b = cform([subst_tok(t, 'k', Lin(kk)) for t in tmpl])
            if b == a: return True
        return False
    # symbolic: seg has var v; template with k = v - d for d in range: seg count = coef*v; tmpl count coef_t*k + d_t
    _, pre, w, v, co, suf = a
    for d in range(0, 8):
        # k = v + d'  where d' may be negative: try k = v - d and k = v + d
        for kk in [Lin(v) + d]:
            tt = [subst_tok(t, 'k', kk) for t in tmpl]
            b = cform(tt)
            if b == a: return True
    return False

def regroup(seq, maxlen=40):
    seq = list(canon(seq))
    changed = True
    while changed:
        changed = False
        for i in range(len(seq) - 1):
            if isinstance(seq[i], Region) and isinstance(seq[i + 1], Region) and seq[i].tmpl == seq[i + 1].tmpl:
                seq[i:i + 2] = [Region(name='R', tmpl=seq[i].tmpl, lo=seq[i].lo + seq[i + 1].lo)]; changed = True; break
        if changed: continue
        for i, t in enumerate(seq):
            if not isinstance(t, Region): continue
            for j in range(i + 2, min(len(seq), i + 1 + maxlen) + 1):
                seg = seq[i + 1:j]
                if any(isinstance(x, (Region, Blank)) for x in seg): break
                if inst_match(seg, t.tmpl):
                    seq[i + 1:j] = []; changed = True; break
            if changed: break
            for j in range(i - 1, max(-1, i - 1 - maxlen), -1):
                seg = seq[j:i]
                if any(isinstance(x, (Region, Blank)) for x in seg): break
                if inst_match(seg, t.tmpl):
                    seq[j:i] = []; changed = True; break
            if changed: break
    return seq

def push_right(seq, idx, m):
    """Rep at seq[idx] moved right over m following literal cells (each must equal the word's first cell)."""
    seq = list(seq); r = seq[idx]; w = list(r.word)
    for _ in range(m):
        if idx + 1 >= len(seq) or not isinstance(seq[idx + 1], int) or seq[idx + 1] != w[0]: return None
        x = seq.pop(idx + 1); seq.insert(idx, x); idx += 1; w = w[1:] + [x]
    seq[idx] = Rep(tuple(w), r.n); return seq

def push_left(seq, idx, m):
    seq = list(seq); r = seq[idx]; w = list(r.word)
    for _ in range(m):
        if idx == 0 or not isinstance(seq[idx - 1], int) or seq[idx - 1] != w[-1]: return None
        x = seq.pop(idx - 1); idx -= 1; seq.insert(idx + 1, x); w = [x] + w[:-1]
    seq[idx] = Rep(tuple(w), r.n); return seq

def variants(stream, maxm=12):
    """Ways of writing the stream with its first two variable repeats shifted."""
    reps = [i for i, t in enumerate(stream) if isinstance(t, Rep) and t.n.c][:2]
    out = [stream]
    for i in reps:
        new = []
        for s in out:
            # index of the i-th rep may have moved; find by counting
            k = reps.index(i)
            idxs = [j for j, t in enumerate(s) if isinstance(t, Rep) and t.n.c]
            if k >= len(idxs): continue
            j = idxs[k]
            for m in range(1, maxm + 1):
                a = push_right(s, j, m)
                if a is None: break
                new.append(a)
            for m in range(1, maxm + 1):
                a = push_left(s, j, m)
                if a is None: break
                new.append(a)
        out += new
    return out

def regroup2(seq, maxlen=40, side=None):
    seq = list(seq)
    changed = True
    while changed:
        changed = False
        for i in range(len(seq) - 1):
            if isinstance(seq[i], Region) and isinstance(seq[i + 1], Region) and seq[i].tmpl == seq[i + 1].tmpl:
                seq[i:i + 2] = [Region(name='R', tmpl=seq[i].tmpl, lo=seq[i].lo + seq[i + 1].lo)]; changed = True; break
        if changed: continue
        for i, t in enumerate(seq):
            if not isinstance(t, Region): continue
            # right of the region
            end = i + 1
            while end < len(seq) and not isinstance(seq[end], (Region, Blank)): end += 1
            stream = seq[i + 1:end]
            for s in variants(stream):
                for j in range(1, min(len(s), maxlen) + 1):
                    if side == 'l' and end == len(seq) and j == len(s): continue
                    if inst_match(s[:j], t.tmpl) and (not OPT['brk'] or is_break(s[:j], s[j:])):
                        seq = seq[:i] + [Region(name='R', tmpl=t.tmpl, lo=t.lo + 1)] + s[j:] + seq[end:]; changed = True; break
                if changed: break
            if changed: break
            if not OPT['left']: continue
            st = i
            while st > 0 and not isinstance(seq[st - 1], (Region, Blank)): st -= 1
            stream = seq[st:i]
            rv = lambda x: x
            for s in variants(stream[::-1]):
                s = s[::-1]
                # variants() on reversed list is not meaningful for push directions; use direct variants too
            for s in variants(stream):
                for j in range(1, min(len(s), maxlen) + 1):
                    if side == 'r' and st == 0 and j == len(s): continue
                    if inst_match(s[len(s) - j:], t.tmpl) and (not OPT['brk'] or is_break(s[:len(s) - j], s[len(s) - j:])):
                        seq = seq[:st] + s[:len(s) - j] + [Region(name='R', tmpl=t.tmpl, lo=t.lo + 1)] + seq[i + 1:]; changed = True; break
                if changed: break
            if changed: break
    return seq

def _cells(seq, n, from_end):
    out = []
    it = reversed(seq) if from_end else iter(seq)
    for t in it:
        if isinstance(t, int): c = [t]
        elif isinstance(t, Rep): c = list(t.word) * max(1, t.n.k if not t.n.c else 1)
        else: break
        out = (c + out) if from_end else (out + c)
        if len(out) >= n: break
    return out[-n:] if from_end else out[:n]

def is_break(left, right):
    """The cut between token lists left|right is not inside a period-3 stretch."""
    a = _cells(left, 4, True); b = _cells(right, 4, False)
    if not a or not b: return True
    x = a + b; p = len(a)
    for i in range(max(0, p - 3), min(len(x) - 3, p + 1)):
        if x[i] != x[i + 3]: return True
    return False

def absorb_lits(seq):
    seq = list(seq); changed = True
    while changed:
        changed = False
        for i, t in enumerate(seq):
            if isinstance(t, Rep) and t.n.c:
                w = list(t.word); L = len(w)
                if seq[i + 1:i + 1 + 2 * L] == w * 2 and all(isinstance(z, int) for z in seq[i + 1:i + 1 + 2 * L]):
                    seq[i:i + 1 + L] = [Rep(t.word, t.n + 1)]; changed = True; break
                if i >= 2 * L and seq[i - 2 * L:i] == w * 2 and all(isinstance(z, int) for z in seq[i - 2 * L:i]):
                    seq[i - L:i + 1] = [Rep(t.word, t.n + 1)]; changed = True; break  # keeps one copy
    return seq

def merge_reps(seq, other):
    """(w)^a (w)^b -> (w)^c when a and b are single variables used nowhere else (sound widening)."""
    from collections import Counter
    cnt = Counter(v for t in list(seq) + list(other) if isinstance(t, Rep) for v in t.n.c)
    seq = list(seq); changed = True
    while changed:
        changed = False
        for i in range(len(seq) - 1):
            a, b = seq[i], seq[i + 1]
            if isinstance(a, Rep) and isinstance(b, Rep) and a.word == b.word and a.n.c and b.n.c:
                if all(cnt[v] == 1 and c == 1 for v, c in list(a.n.c.items()) + list(b.n.c.items())) and len(a.n.c) == 1 and len(b.n.c) == 1:
                    v = fresh(); seq[i:i + 2] = [Rep(a.word, Lin(v) + (a.n.k + b.n.k))]; cnt[v] = 1; changed = True; break
    return seq

def widen_consts(seq, other, cap=1):
    from collections import Counter
    cnt = Counter(v for t in list(seq) + list(other) if isinstance(t, Rep) for v in t.n.c)
    out = []
    for t in seq:
        if isinstance(t, Rep) and len(t.n.c) == 1:
            (v, c), = t.n.c.items()
            if cnt[v] == 1 and t.n.k > cap:
                t = Rep(t.word, Lin(fresh()) * c + cap) if c != 1 else Rep(t.word, Lin(fresh()) + cap)
        out.append(t)
    return out

LIB = []
def make_regions(seq, maxlen=24, side=None):
    """Two adjacent explicit instances of a library template become a region."""
    seq = list(seq)
    for T in LIB:
        changed = True
        while changed:
            changed = False
            for i in range(len(seq)):
                if isinstance(seq[i], (Region, Blank)): continue
                for j in range(i + 1, min(len(seq), i + maxlen) + 1):
                    if isinstance(seq[j - 1], (Region, Blank)): break
                    if not inst_match(seq[i:j], T): continue
                    for j2 in range(j + 1, min(len(seq), j + maxlen) + 1):
                        if isinstance(seq[j2 - 1], (Region, Blank)): break
                        if (side == 'l' and j2 == len(seq)) or (side == 'r' and i == 0): continue
                        if inst_match(seq[j:j2], T) and is_break(seq[:i], seq[i:]) and is_break(seq[:j2], seq[j2:]):
                            seq[i:j2] = [Region(name='R', tmpl=T, lo=2)]; changed = True; break
                    if changed: break
                if changed: break
    return seq
