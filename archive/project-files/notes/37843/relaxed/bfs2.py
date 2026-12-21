import sys, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py')
from tok import round_, show, SEP, cells
from scan import parse, segs
def kinds(t):
    g = segs(t); out = set()
    for i, x in enumerate(g):
        if type(x) is str and i + 1 < len(g) and g[i + 1] == '|': out.add(x)
    if '1111' in cells(t): out.add('1111')
    return out
def bfs(start, R, maxtape=400):
    key = lambda n: tuple(tuple(x) if type(x) is list else x for x in n)
    front = {key(start)}; seen = set(front); par = {}; C = collections.Counter(); ex = {}
    for r in range(R):
        nxt = set()
        for tt in front:
            t = [list(x) if type(x) is tuple else x for x in tt]
            opts = [t]
            if t and type(t[0]) is list and len(t) > 1 and t[1:5] == SEP: opts.append(t[1:])
            for o in opts:
                n, _ = round_(o)
                if n is None: print('HALT from', show(o)); return
                if len(n) > maxtape: continue
                k = key(n)
                if k not in seen:
                    seen.add(k); nxt.add(k); par[k] = tt
                    for w in kinds(n):
                        C[w] += 1
                        if w not in ex: ex[w] = k
        front = nxt
    print(len(seen), dict(C))
    for w in ('"110"', '"1110"', '1111'):
        if w in ex:
            k = ex[w]; ch = []
            while k in par and len(ch) < 12: ch.append(k); k = par[k]
            print('example', w)
            for c in reversed(ch): print('   ', show([list(x) if type(x) is tuple else x for x in c])[:140])
bfs(parse(sys.argv[1]), int(sys.argv[2]))
