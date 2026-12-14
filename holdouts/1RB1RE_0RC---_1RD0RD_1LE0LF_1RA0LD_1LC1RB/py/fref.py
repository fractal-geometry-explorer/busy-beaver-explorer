"""A second transcription of F (lean/Chain.lean) of 1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB, with case names, a
plain machine, and the read-back `decode` of lean/Hybrid.lean (14 December 2026).

  F(node) -> (next node | 'halt' | None for stuck, case name); a node is (kind, A, B, env), env head first, T(n) as
  ('t', n, 0, env).  steps_to(node, target): machine steps from one node's configuration to another's.
  run_to_next / run_to_good: the fallback of lean/Hybrid.lean (to the first node read back / the first one F covers).

  python3 py/fref.py      walks the orbit of F from d 1 0 [] to its first stuck node (move 98,042,680; ~15 min)
"""
def canon(e):
    out = []
    for g, c in reversed(e):
        # canon (x :: rest) = mergeHd x (canon rest)
        if out and out[0][0] == 1:
            g2, c2 = out[0]; out[0] = (g, c + c2 + 1)
        else:
            out.insert(0, (g, c))
    return out
def mkT(n, e):
    while e and e[0][0] == 1:
        n += e[0][1] + 1; e = e[1:]
    return ('t', n, 0, e)
def F(nd):
    k, a, b, e = nd
    if k == 'd':
        if a >= 3:
            A = a - 3
            if not e: return ('d', A + 1, b + 2, []), 'sw0'
            g, c = e[0]; r = e[1:]
            if g >= 3: return ('d', A + 1, b + 2, [(g - 2, c)] + r), 'sw'
            if g == 1:
                if c >= 2: return ('d', A + 1, b + 3, [(1, c - 2)] + r), 'odd'
                if c == 1:
                    if not r: return ('d', A + 1, b + 3, []), 'oe1n'
                    if r[0][0] >= 1: return ('d', A + 1, b + 3, r), 'oe1'
                    if len(r) == 1: return ('d', A + 1, b + r[0][1] + 4, []), 'oe1zn'
                    if r[1][0] >= 1: return ('d', A + 1, b + r[0][1] + 4, [(r[1][0] - 1, r[1][1])] + r[2:]), 'oe1z'
                    return None, 'stuck'
                if c == 0:
                    if not r: return ('p', A + 1, b + 3, []), 'oe0n'
                    g2, c2 = r[0]
                    if g2 >= 5: return ('p', A + 1, b + 3, [(g2 - 5, c2)] + r[1:]), 'oe0'
                    if g2 == 3: return 'halt', 'halt_oe0'
                    if g2 == 0 and c2 >= 1:
                        if b % 2 == 1: return ('d', 1, 0, canon([(A + 2, b + 2), (0, c2 - 1)] + r[1:])), 'oe0z_odd'
                        return ('d', A + 2, 0, [(2, b + 1), (0, c2 - 1)] + r[1:]), 'oe0z_even'
                    return None, 'stuck'
            if g == 2:
                if not r: return ('d', A + 1, b + c + 3, []), 'abn'
                if r[0][0] >= 1: return ('d', A + 1, b + c + 3, [(r[0][0] - 1, r[0][1])] + r[1:]), 'ab'
                if r[0][1] >= 2: return ('d', A + 1, b + c + 4, [(1, r[0][1] - 2)] + r[1:]), 'ab_z'
                return None, 'stuck'
            return None, 'stuck'
        if a == 2:
            if not e: return ('d', 1, 0, [(1, b + 1)]), 'end2n'
            if e[0][0] >= 1: return ('d', 1, 0, canon([(1, b + 1), (e[0][0] - 1, e[0][1])] + e[1:])), 'end2'
            return None, 'stuck'
        n = b + 3 if a == 1 else b + 2
        if not e: return mkT(n, []), 'end%dn' % a
        if e[0][0] >= 1: return mkT(n, [(e[0][0] - 1, e[0][1])] + e[1:]), 'end%d' % a
        return None, 'stuck'
    if k == 't':
        n = a
        if e and e[0][0] == 2: return 'halt', 'halt_t'
        if n >= 1:
            if not e: return ('d', 2 * n + 2, 0, []), 'tbn'
            g, c = e[0]
            if g >= 5: return ('d', 2 * n + 2, 0, [(g - 4, c)] + e[1:]), 'tb'
            if g == 0 and c >= 1: return ('d', 2 * n - 1, 0, [(1, c - 1)] + e[1:]), 'tseg'
        return None, 'stuck'
    if k == 'p':
        g = e[0][0] if e else None
        if g is None or g >= 5:
            ne = [] if g is None else [(g - 3, e[0][1])] + e[1:]
            if b % 2 == 1: return ('d', 1, 0, canon([(a + 1, b + 2)] + ne)), 'podd'
            if a >= 2: return ('d', a - 1, b + 4, [] if g is None else [(g - 4, e[0][1])] + e[1:]), 'peven'
            return None, 'stuck'
        if g in (3, 4) and b % 2 == 1:
            return ('d', 1, 0, canon([(a + 1, b + 2), (g - 3, e[0][1])] + e[1:])), 'podd%d' % g
        return None, 'stuck'

M = "1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB"
TR = {}
for i, tr in enumerate(M.split('_')):
    for r in (0, 1):
        t = tr[3 * r:3 * r + 3]
        TR[(i, r)] = None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
C, E = 2, 4
def ebits(e):
    s = []
    for g, c in e: s += [0] * g + [1, 0] * c + [1]
    return s
def tape_of(nd):
    """(cells, head index, state); left end of the tape is cell 0 region (we pad)"""
    k, a, b, e = nd
    if k == 't': L = []; R = [0, 1] * a + ebits(e); st = E
    else:
        L = [1] * a + [0, 1] * b + ([1, 1, 1] if k == 'p' else []) + [0]
        R = [0] + ebits(e); st = C
    return L, R, st
def decode(cells, h, st):
    # cells: list, everything outside is 0; head index h
    if st == C:
        if cells[h] != 0 or h == 0 or cells[h - 1] != 0: return None
        l = cells[:h - 1][::-1]  # nearest first
        while l and l[-1] == 0: l.pop()
        r = cells[h + 1:]
        while r and r[-1] == 0: r.pop()
        e = envD(r)
        def leftD(l):
            B = 0
            while len(l) >= 2 + 2 * B and l[2 * B] == 1 and l[2 * B + 1] == 0: B += 1
            rest = l[2 * B:]
            return (len(rest), B) if all(x == 1 for x in rest) else None
        x = leftD(l)
        if x: return ('d', x[0], x[1], canon(e))
        if l[:4] == [1, 1, 1, 0]:
            x = leftD(l[4:])
            if x: return ('p', x[0], x[1], canon(e))
        return None
    if st == E:
        if any(cells[:h]): return None
        r = cells[h:]
        while r and r[-1] == 0: r.pop()
        n = 0
        while len(r) >= 2 * n + 2 and r[2 * n] == 0 and r[2 * n + 1] == 1: n += 1
        return mkT(n, canon(envD(r[2 * n:])))
    return None
def envD(r):
    out = []; i = 0
    while i < len(r):
        g = 0
        while i < len(r) and r[i] == 0: g += 1; i += 1
        p = 0
        while i + 1 < len(r) and r[i] == 1 and r[i + 1] == 0: p += 1; i += 2
        if i < len(r) and r[i] == 1: out.append((g, p)); i += 1
        elif p >= 1: out.append((g, p - 1)); i -= 1  # put back the 0... the 1 of the last pair ends the block
        else: raise ValueError
    return out
def run_to_next(nd, maxsteps=10 ** 7):
    """machine steps from nd until decode gives a node again (after >= 1 step); returns (node|'halt', steps)"""
    L, R, st = tape_of(nd)
    pad = 64
    cells = [0] * pad + L + R + [0] * pad
    h = pad + len(L)
    s = 0
    while s < maxsteps:
        if h < 1 or h >= len(cells) - 1:
            ext = [0] * len(cells)
            if h < 1: cells = ext + cells; h += len(ext)
            else: cells = cells + ext
        t = TR[(st, cells[h])]
        if t is None: return 'halt', s
        cells[h] = t[0]; h += t[1]; st = t[2]; s += 1
        # left end of tape: first nonzero... decode measures from tape left end; T requires nothing left of head
        if st in (C, E):
            d = decode(cells, h, st)
            if d is not None: return d, s
    return None, s
def norm_cfg(cells, h, st):
    i = 0
    while i < len(cells) and cells[i] == 0: i += 1
    j = len(cells)
    while j > 0 and cells[j - 1] == 0: j -= 1
    lo = min(i, h); hi = max(j, h + 1)
    return (tuple(cells[lo:hi]), h - lo, st)
def cfg_of(nd):
    L, R, st = tape_of(nd); cells = L + R
    return norm_cfg(cells, len(L), st)
def steps_to(nd, target, maxsteps=10 ** 6):
    tg = cfg_of(target) if target != 'halt' else None
    L, R, st = tape_of(nd)
    pad = 64
    cells = [0] * pad + L + R + [0] * pad
    h = pad + len(L); s = 0
    while s < maxsteps:
        if h < 1 or h >= len(cells) - 1:
            ext = [0] * len(cells)
            if h < 1: cells = ext + cells; h += len(ext)
            else: cells = cells + ext
        t = TR[(st, cells[h])]
        if t is None: return ('halt', s) if target == 'halt' else None
        cells[h] = t[0]; h += t[1]; st = t[2]; s += 1
        if target != 'halt' and st == tg[2] and norm_cfg(cells, h, st) == tg: return s
    return None
def run_to_good(nd, maxsteps=10 ** 6):
    """raw machine steps until decode gives a node where F is not stuck"""
    L, R, st = tape_of(nd)
    pad = 64
    cells = [0] * pad + L + R + [0] * pad
    h = pad + len(L); s = 0
    while s < maxsteps:
        if h < 1 or h >= len(cells) - 1:
            ext = [0] * len(cells)
            if h < 1: cells = ext + cells; h += len(ext)
            else: cells = cells + ext
        t = TR[(st, cells[h])]
        if t is None: return 'halt', s
        cells[h] = t[0]; h += t[1]; st = t[2]; s += 1
        if st in (C, E):
            d = decode(cells, h, st)
            if d is not None and F(d)[0] is not None: return d, s
    return None, s


if __name__ == '__main__':
    nd, i = ('d', 1, 0, []), 0
    while True:
        r, k = F(nd)
        if r is None or r == 'halt':
            print('move', i + 1, 'from', nd, ':', 'stuck' if r is None else 'halt', '(' + k + ')')
            break
        nd, i = r, i + 1
