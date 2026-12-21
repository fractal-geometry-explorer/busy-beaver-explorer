import random, sys
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py')
from tok import Sim, cells, show, SEP
from scan import segs
STOPBAD = False
def bad(t):
    g = segs(t)
    return any(type(x) is str and x in ('"110"', '"1110"') and i + 1 < len(g) and g[i + 1] == '|' for i, x in enumerate(g))
def run(seed, R, p, sep_only):
    rng = random.Random(seed); s = Sim(); hist = []
    while not s.halted and s.rounds < R and len(s.toks) < 3000:
        t = s.toks
        if t and type(t[0]) is list and len(t) > 1 and (not sep_only or t[1:5] == SEP) and rng.random() < p:
            t.pop(0); hist.append('CUT')
        hist.append(show(s.toks)[:150])
        if bad(s.toks) and STOPBAD: return "BAD", hist
        if not s.jump_if(): s.explicit()
    return ('HALT' if s.halted else 'ok'), hist
if __name__ == '__main__':
    p = float(sys.argv[3]); so = sys.argv[4] == '1'
    a, b = map(int, sys.argv[1].split('-'))
    res = {}
    for seed in range(a, b + 1):
        r, h = run(seed, int(sys.argv[2]), p, so)
        res[r] = res.get(r, 0) + 1
        if r != 'ok' and res[r] <= 1:
            print(seed, r); print('\n'.join(h[-14:]))
    print(res)
