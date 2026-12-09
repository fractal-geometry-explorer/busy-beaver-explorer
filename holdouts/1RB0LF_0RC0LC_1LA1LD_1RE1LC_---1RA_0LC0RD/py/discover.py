"""Discover the wall events of 1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD with bbtools.symtm (symbolic runs).

Forms (w = 0101111, c = 0111110 the converted word):
  record / right-mover RM:  Y w^k 010111 B> R
  left-mover LM:            Y w^k F> 0 R
A wall is one of ten literals W_s between runs w^n.  LM arrives at W_s with one converted block to its right.
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
from bbtools.symtm import Config, run, TouchContext, Rep, Ctx
from bbtools.machine import Machine
M = "1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD"
m = Machine.parse(M)
WALLS = ["01011", "01111", "0101101", "11", "01", "1111", "0101", "011111", "1", "011"]
WORD = (0, 1, 0, 1, 1, 1, 1)
CONV = (0, 1, 1, 1, 1, 1, 0)
sp = lambda s: " ".join(s)

def final(start):
    c = Config.parse(start)
    try:
        run(m, c, lambda c: False, max_moves=5000)
    except TouchContext:
        return c
    raise RuntimeError("no touch")

def left_cells(toks):
    """tokens after Y: (count expr of leading w-run, literal string after it)"""
    assert isinstance(toks[0], Ctx)
    k = None; rest = []
    for t in toks[1:]:
        if isinstance(t, Rep):
            assert k is None and t.word == WORD; k = t.n
        else:
            rest.append(str(t))
    return k, "".join(rest)

def parse_tail(lit):
    """lit = W' w^d 010111  -> (W', d)"""
    assert lit.endswith("010111"); body = lit[:-6]; d = 0
    while body.endswith("0101111") and body[:-7] in WALLS + [""]:
        body = body[:-7]; d += 1
        if body in WALLS: break
    return body, d

def events():
    out = {}
    for s, W in enumerate(WALLS):
        for c0 in range(4):
            try:
                c = final(f"Y (0101111)^a+{c0} {sp(W)} F> 0 {sp('0111110')} R")
            except Exception:
                continue
            break
        if c.state == 1:   # B: reflected
            k, lit = left_cells(c.left)
            # move leading blocks of lit into the run
            extra = 0
            while lit.startswith("0101111") and lit[7:] and parse_ok(lit[7:]):
                lit = lit[7:]; extra += 1
            Wn, d = parse_tail(lit)
            out[s] = dict(kind="R", need=c0, dleft=extra - c0 + (k.k if k is not None else 0), new=Wn, d=d, steps=str(c.steps), fin=str(c))
        else:
            out[s] = dict(kind="T", need=c0, fin=str(c), steps=str(c.steps))
    return out

def parse_ok(lit):
    try:
        Wn, d = parse_tail(lit); return Wn in WALLS
    except AssertionError:
        return False

def rm_cross(s, X):
    c = final(f"Y 0 1 0 1 1 1 B> {sp(X)} 0 1 1 1 1 1 0 R")
    k, lit = left_cells(c.left)
    return c, lit

if __name__ == "__main__":
    ev = events()
    for s, e in ev.items():
        print(s, WALLS[s], e)
