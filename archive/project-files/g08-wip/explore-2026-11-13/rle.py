"""Alignment-free form of a MacroRun tape side.
side_form(entries) -> list of elements in tape order: ('L', cells tuple) or ['R', word, count, src]
A stack entry [block, c] with c >= MINB is a long run: its middle becomes an R element in the smallest rotation of
its primitive root, extended by whole copies found in the cells next to it; everything else is literal cells."""
MINB = 4

def root(x):
    n = len(x)
    for p in range(1, n + 1):
        if n % p == 0 and x == x[:p] * (n // p): return x[:p]

def minrot(w):
    return min(w[j:] + w[:j] for j in range(len(w)))

def _extend(seq):
    seq = [list(el) if el[0] == 'R' else ['L', list(el[1])] for el in seq]
    changed = True
    while changed:
        changed = False
        for i, el in enumerate(seq):
            if el[0] != 'R': continue
            w = list(el[1]); p = len(w)
            if i > 0 and seq[i - 1][0] == 'L':
                L = seq[i - 1][1]
                while len(L) >= p and L[-p:] == w: del L[-p:]; el[2] += 1; changed = True
            if i + 1 < len(seq) and seq[i + 1][0] == 'L':
                L = seq[i + 1][1]
                while len(L) >= p and L[:p] == w: del L[:p]; el[2] += 1; changed = True
        seq2 = []
        for el in seq:
            if el[0] == 'L' and not el[1]: changed = True; continue
            if el[0] == 'R' and seq2 and seq2[-1][0] == 'R' and seq2[-1][1] == el[1]:
                seq2[-1][2] += el[2]; changed = True
                if el[3][1] > seq2[-1][3][1]: seq2[-1][3] = el[3]
                continue
            seq2.append(el)
        seq = seq2
    return seq

def side_form(entries):
    seq = []            # ('L', list) / ['R', w, n, src]
    def lit(cells):
        if not cells: return
        if seq and seq[-1][0] == 'L': seq[-1][1].extend(cells)
        else: seq.append(['L', list(cells)])
    for e in entries:
        x, c = e
        if c < MINB: lit(x * c); continue
        r = root(x); w = minrot(r); p = len(r)
        j = next(j for j in range(p) if r[j:] + r[:j] == w)      # w starts at offset j in the run
        total = len(x) * c
        n = (total - j) // p; tail = (total - j) - n * p
        lit(r[:j])
        if seq and seq[-1][0] == 'R' and seq[-1][1] == w:
            seq[-1][2] += n
            if c > seq[-1][3][1]: seq[-1][3] = e
        else: seq.append(['R', w, n, e])
        lit(w[:tail])
    seq = _extend(seq)
    # a run is kept only if it is at least MINB + 2 blocks long (then every alignment sees it)
    k = len(entries[0][0]) if entries else 1
    out = []
    for el in seq:
        if el[0] == 'R' and el[2] * len(el[1]) >= (MINB + 2) * k: out.append(el); continue
        cells = list(el[1]) if el[0] == 'L' else list(el[1]) * el[2]
        if out and out[-1][0] == 'L': out[-1] = ('L', out[-1][1] + tuple(cells))
        else: out.append(('L', tuple(cells)))
    out = _extend(out)
    return [('L', tuple(el[1])) if el[0] == 'L' else el for el in out]

def form(run):
    return side_form(run.left[1:]), side_form(list(reversed(run.right[1:])))
