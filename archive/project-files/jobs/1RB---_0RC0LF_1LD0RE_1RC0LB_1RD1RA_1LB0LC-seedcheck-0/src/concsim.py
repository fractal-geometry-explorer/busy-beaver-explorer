"""Concrete check of a symbolic configuration: instantiate with small values, run the real machine, report the first
long turn whose shape is a seed (or a halt / no seed within the budget)."""
import sys, random, re, pickle
sys.path.insert(0, '.')
from seeds import *
from concheck import cells
from go2 import key
TT = {0: [(1,1,1), None], 1: [(0,1,2), (0,-1,5)], 2: [(1,-1,3), (0,1,4)], 3: [(1,1,2), (0,-1,1)], 4: [(1,1,3), (1,1,0)], 5: [(1,-1,1), (0,-1,2)]}
def concrete(c, rng):
    env = {}
    L = cells(c.left, env, rng); R = cells(c.right, env, rng)
    return L, R
def run_conc(L, st, R, index, maxsteps=2_000_000):
    pad = 4000
    t = [0] * pad + L + R + [0] * pad; h = pad + len(L); lo = hi = h; lastd = None; segh = h
    for i in range(maxsteps):
        if h < 5 or h > len(t) - 5:
            t = [0] * pad + t + [0] * pad; h += pad; segh += pad
        r = t[h]; tr = TT[st][r]
        if tr is None: return ('HALT', i)
        w, d, s = tr
        if d != lastd:
            if lastd is not None and abs(h - segh) > 30:
                a = ''.join(map(str, t[:h])).lstrip('0'); b = ''.join(map(str, t[h:])).rstrip('0')
                k = re.sub(r'n\d+', 'n', key(Config(abs_left(a), st, abs_right(b))))
                if k in index: return ('seed', index[k], i)
            segh = h; lastd = d
        t[h] = w; h += d; st = s
    return ('none', None, maxsteps)
