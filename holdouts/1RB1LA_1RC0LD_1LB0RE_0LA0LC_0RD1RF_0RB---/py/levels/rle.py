"""Exact run-length simulator for 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB--- with round-level jumps.
Tape: two stacks of blocks [word, n]; words are cell strings in absolute left-to-right order.
Head is between cells: dir R reads top of right stack, dir L reads top of left stack."""
import sys
MSTR = "1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---"
TR = []
for s in MSTR.split("_"):
    r = []
    for b in (0, 1):
        x = s[3*b:3*b+3]
        r.append(None if x[2] == '-' else (x[0], 1 if x[1] == 'R' else -1, ord(x[2]) - 65))
    TR.append(r)
WORDS = ["110", "001", "100", "011"]

def cross_word(w, q, d):
    """head enters word w moving in direction d (1: from the left, -1: from the right) in state q.
    Returns (q', w', steps) if it leaves on the far side, else None."""
    w = list(w); p = 0 if d == 1 else len(w) - 1; st = 0
    while 0 <= p < len(w):
        tr = TR[q][int(w[p])]
        if tr is None: return None
        w[p] = tr[0]; p += tr[1]; q = tr[2]; st += 1
        if st > 200: return None
    if (d == 1 and p >= len(w)) or (d == -1 and p < 0):
        return (q, "".join(w), st)
    return None

CROSS = {}
for w in WORDS:
    for q in range(6):
        for d in (1, -1):
            r = cross_word(w, q, d)
            if r and r[0] == q: CROSS[(w, q, d)] = r

class Sim:
    def __init__(self):
        self.L = []; self.R = []; self.q = 0; self.d = 1; self.steps = 0; self.halted = False
    @staticmethod
    def push(stk, cell, side):
        # side 'L': stack top is rightmost; word cells absolute order
        stk.append([cell, 1]) if not (stk and stk[-1][0] == cell and len(cell) > 1) else None
        if len(cell) == 1:
            # try to form a word from the top three single cells
            if len(stk) >= 3 and all(len(stk[-i][0]) == 1 and stk[-i][1] == 1 for i in (1, 2, 3)):
                if side == 'L': w = stk[-3][0] + stk[-2][0] + stk[-1][0]
                else: w = stk[-1][0] + stk[-2][0] + stk[-3][0]
                if w in ("110", "001"):
                    del stk[-3:]
                    if stk and stk[-1][0] == w: stk[-1][1] += 1
                    else: stk.append([w, 1])
    @staticmethod
    def pop(stk, side):
        if not stk: return "0"
        top = stk[-1]
        if len(top[0]) == 1:
            if top[1] == 1: stk.pop()
            else: top[1] -= 1
            return top[0]
        w = top[0]
        if top[1] == 1: stk.pop()
        else: top[1] -= 1
        # unfold one copy into cells
        if side == 'L':   # take rightmost cell, push remaining cells left-to-right
            for c in w[:-1]: stk.append([c, 1])
            return w[-1]
        else:
            for c in reversed(w[1:]): stk.append([c, 1])
            return w[0]
    def step(self):
        q, d = self.q, self.d
        src, sside = (self.R, 'R') if d == 1 else (self.L, 'L')
        # acceleration
        if src and len(src[-1][0]) == 3:
            key = (src[-1][0], q, d)
            if key in CROSS:
                w, n = src.pop()
                _, w2, st = CROSS[key]
                dst = self.L if d == 1 else self.R
                if dst and dst[-1][0] == w2: dst[-1][1] += n
                else: dst.append([w2, n])
                self.steps += st * n
                return 'x'
        c = self.pop(src, sside)
        tr = TR[q][int(c)]
        if tr is None:
            self.halted = True; self.push(src, c, sside); return 'H'
        w, mv, nq = tr
        self.steps += 1
        if mv == 1: self.push(self.L, w, 'L')
        else: self.push(self.R, w, 'R')
        self.q = nq; self.d = mv
        return 's'

def tokens(L):
    """left stack (absolute order) -> canonical token list over t=110: ints for t-runs, '0'/'1' cells"""
    cells = []
    for w, n in L:
        cells.append((w, n))
    out = []
    def addt(n):
        if out and isinstance(out[-1], int): out[-1] += n
        else: out.append(n)
    for w, n in cells:
        if w == "110": addt(n)
        else:
            for _ in range(n):
                for ch in w: out.append(ch)
    # re-tokenize single cells that form 110 greedily
    res = []
    i = 0
    flat = []
    for x in out:
        flat.append(x)
    # merge sequences of cells '1','1','0'
    j = 0
    while j < len(flat):
        x = flat[j]
        if not isinstance(x, int) and j + 2 < len(flat) and flat[j] == '1' and flat[j+1] == '1' and flat[j+2] == '0':
            if res and isinstance(res[-1], int): res[-1] += 1
            else: res.append(1)
            j += 3
        elif isinstance(x, int):
            if res and isinstance(res[-1], int): res[-1] += x
            else: res.append(x)
            j += 1
        else:
            res.append(x); j += 1
    while res and res[0] == '0': res.pop(0)
    return res

def tstr(tk):
    s = " ".join(("t^%d" % x if x > 1 else "t") if isinstance(x, int) else x for x in tk)
    return s
